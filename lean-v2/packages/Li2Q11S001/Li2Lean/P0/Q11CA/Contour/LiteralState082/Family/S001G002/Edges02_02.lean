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
def q11EdgeS001G002082P02U : Rat := ((2382135783798485845709 : Rat) / 1251329154416355205000)
def q11EdgeS001G002082P02LogArgument : Rat := ((5683283665796736913378056456091616953712681 : Rat) / 1565824652692350529045644796730592025000000)
def q11EdgeS001G002082P02AtanArgument : Rat := ((2382135783798485845709 : Rat) / 93342237725000000000)
theorem q11EdgeS001G002082P02U_exact : q11EdgeS001G002082X - pinnedEdge 2 = q11EdgeS001G002082P02U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 32 - (16 : Int) * 1251329154416355205000) * (1251329154416355205000 : Int) = (2382135783798485845709 : Int) * 1251329154416355205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G002082X - pinnedEdge 2) = N3.frac (2382135783798485845709) (1251329154416355205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082P02U = N3.frac (2382135783798485845709) (1251329154416355205000) := rfl
  have hInt9 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2382135783798485845709 : Int) * 1251329154416355205000 = (2382135783798485845709 : Int) * 1251329154416355205000 := rfl
  have hBridge12 : (q11EdgeS001G002082X - pinnedEdge 2) = q11EdgeS001G002082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082P02LogArgument_exact : q11EdgeS001G002082P02U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082P02LogArgument := by
  have hBridge1 : q11EdgeS001G002082P02U = N3.frac (2382135783798485845709) (1251329154416355205000) := rfl
  have hInt2 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382135783798485845709 : Int) * (2382135783798485845709 : Int) * (1565824652692350529045644796730592025000000 : Int) = (5674570892453226500202431456091616953712681 : Int) * 1251329154416355205000 * 1251329154416355205000 := rfl
  have hBridge6 : (q11EdgeS001G002082P02U * q11EdgeS001G002082P02U) = N3.frac (5674570892453226500202431456091616953712681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02U ^ 2) = (q11EdgeS001G002082P02U * q11EdgeS001G002082P02U) := pow_two q11EdgeS001G002082P02U
  have hBridge8 : (q11EdgeS001G002082P02U ^ 2) = N3.frac (5674570892453226500202431456091616953712681) (1565824652692350529045644796730592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5674570892453226500202431456091616953712681 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 1565824652692350529045644796730592025000000) * (1565824652692350529045644796730592025000000 : Int) = (5683283665796736913378056456091616953712681 : Int) * 1565824652692350529045644796730592025000000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082P02U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (5683283665796736913378056456091616953712681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082P02LogArgument = N3.frac (5683283665796736913378056456091616953712681) (1565824652692350529045644796730592025000000) := rfl
  have hInt23 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5683283665796736913378056456091616953712681 : Int) * 1565824652692350529045644796730592025000000 = (5683283665796736913378056456091616953712681 : Int) * 1565824652692350529045644796730592025000000 := rfl
  have hBridge26 : ((q11EdgeS001G002082P02U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082P02AtanArgument_exact : q11EdgeS001G002082P02U / q11EdgeS001G002082Y = q11EdgeS001G002082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G002082P02U = N3.frac (2382135783798485845709) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2382135783798485845709 : Int) * 250265830883271041 * (93342237725000000000 : Int) = (2382135783798485845709 : Int) * 1251329154416355205000 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082P02U / q11EdgeS001G002082Y) = N3.frac (2382135783798485845709) (93342237725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082P02AtanArgument = N3.frac (2382135783798485845709) (93342237725000000000) := rfl
  have hInt10 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2382135783798485845709 : Int) * 93342237725000000000 = (2382135783798485845709 : Int) * 93342237725000000000 := rfl
  have hBridge13 : (q11EdgeS001G002082P02U / q11EdgeS001G002082Y) = q11EdgeS001G002082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082P02LogK : Int := 2
def q11EdgeS001G002082P02LogDown : Rat := ((997690971295 : Rat) / 1099511627776)
def q11EdgeS001G002082P02LogUp : Rat := ((31177842853 : Rat) / 34359738368)
def q11EdgeS001G002082P02LogY : Rat := ((-101820656481 : Rat) / 2097202599071)
theorem q11EdgeS001G002082P02LogK_exact : logRed q11EdgeS001G002082P02LogArgument = q11EdgeS001G002082P02LogK := by
  have hBridge1 : q11EdgeS001G002082P02LogArgument = N3.frac (5683283665796736913378056456091616953712681) (1565824652692350529045644796730592025000000) := rfl
  have hInt2 : (1565824652692350529045644796730592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-494914528234026974156126565987788599802279 : Int) * 5683283665796736913378056456091616953712681 + (1796331185258573018396355976408169702268623 : Int) * 1565824652692350529045644796730592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082P02LogArgument.num = (5683283665796736913378056456091616953712681 : Int) ∧ q11EdgeS001G002082P02LogArgument.den = (1565824652692350529045644796730592025000000 : Nat) := N3.canonical hInt2 (-494914528234026974156126565987788599802279) (1796331185258573018396355976408169702268623) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5683283665796736913378056456091616953712681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5683283665796736913378056456091616953712681 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5683283665796736913378056456091616953712681 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (5683283665796736913378056456091616953712681 : Int) * 1 * (6263298610769402116182579186922368100000000 : Int) = (5683283665796736913378056456091616953712681 : Int) * 1565824652692350529045644796730592025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082P02LogArgument / pow2z (2 : Int)) = N3.frac (5683283665796736913378056456091616953712681) (6263298610769402116182579186922368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (5683283665796736913378056456091616953712681 : Int) * 3 ≤ (4 : Int) * 6263298610769402116182579186922368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8003343445687397724596147379414621538861957 rfl
  have hBridge42 : (q11EdgeS001G002082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6263298610769402116182579186922368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6263298610769402116182579186922368099999999 rfl
  have hInt45 : (2 : Int) * 6263298610769402116182579186922368100000000 ≤ (5683283665796736913378056456091616953712681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4523253775851406507769010994430114661138043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G002082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G002082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5683283665796736913378056456091616953712681 : Int) - (Nat.log2 1565824652692350529045644796730592025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G002082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G002082P02LogDown_exact : rdn (q11EdgeS001G002082P02LogArgument / pow2z q11EdgeS001G002082P02LogK) = q11EdgeS001G002082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G002082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P02LogArgument = N3.frac (5683283665796736913378056456091616953712681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6263298610769402116182579186922368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5683283665796736913378056456091616953712681 : Int) * 1 * (6263298610769402116182579186922368100000000 : Int) = (5683283665796736913378056456091616953712681 : Int) * 1565824652692350529045644796730592025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P02LogArgument / pow2z q11EdgeS001G002082P02LogK) = N3.frac (5683283665796736913378056456091616953712681) (6263298610769402116182579186922368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6263298610769402116182579186922368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997690971295 : Int) * 6263298610769402116182579186922368100000000 ≤ (5683283665796736913378056456091616953712681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3773635016906898357690836313984643423027456 rfl
  have hInt18 : (5683283665796736913378056456091616953712681 : Int) * 1099511627776 < ((997690971295 : Int)+1) * 6263298610769402116182579186922368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2489663593862503758491742872937724676972543 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082P02LogArgument / pow2z q11EdgeS001G002082P02LogK)) = N3.frac (997690971295) 1099511627776 := root129_rdn_cert (997690971295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P02LogDown = N3.frac (997690971295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997690971295 : Int) * 1099511627776 = (997690971295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082P02LogArgument / pow2z q11EdgeS001G002082P02LogK)) = q11EdgeS001G002082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P02LogUp_exact : rup (q11EdgeS001G002082P02LogArgument / pow2z q11EdgeS001G002082P02LogK) = q11EdgeS001G002082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G002082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P02LogArgument = N3.frac (5683283665796736913378056456091616953712681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6263298610769402116182579186922368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5683283665796736913378056456091616953712681 : Int) * 1 * (6263298610769402116182579186922368100000000 : Int) = (5683283665796736913378056456091616953712681 : Int) * 1565824652692350529045644796730592025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P02LogArgument / pow2z q11EdgeS001G002082P02LogK) = N3.frac (5683283665796736913378056456091616953712681) (6263298610769402116182579186922368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6263298610769402116182579186922368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997690971296 : Int)-1) * 6263298610769402116182579186922368100000000 < (5683283665796736913378056456091616953712681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3773635016906898357690836313984643423027455 rfl
  have hInt18 : (5683283665796736913378056456091616953712681 : Int) * 1099511627776 ≤ (997690971296 : Int) * 6263298610769402116182579186922368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2489663593862503758491742872937724676972544 rfl
  have hBridge19 : (rup (q11EdgeS001G002082P02LogArgument / pow2z q11EdgeS001G002082P02LogK)) = N3.frac (997690971296) 1099511627776 := root129_rup_cert (997690971296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P02LogUp = N3.frac (31177842853) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997690971296 : Int) * 34359738368 = (31177842853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082P02LogArgument / pow2z q11EdgeS001G002082P02LogK)) = q11EdgeS001G002082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P02LogY_exact : logCoordinate q11EdgeS001G002082P02LogDown = q11EdgeS001G002082P02LogY := by
  have hBridge1 : q11EdgeS001G002082P02LogDown = N3.frac (997690971295) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((997690971295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-101820656481 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082P02LogDown - (1 : Rat)) = N3.frac (-101820656481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((997690971295 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2097202599071 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082P02LogDown + (1 : Rat)) = N3.frac (2097202599071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101820656481 : Int) * 1099511627776 * (2097202599071 : Int) = (-101820656481 : Int) * 1099511627776 * (2097202599071 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082P02LogDown - (1 : Rat)) / (q11EdgeS001G002082P02LogDown + (1 : Rat))) = N3.frac (-101820656481) (2097202599071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082P02LogDown = ((q11EdgeS001G002082P02LogDown - (1 : Rat)) / (q11EdgeS001G002082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082P02LogDown = N3.frac (-101820656481) (2097202599071) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt23 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101820656481 : Int) * 2097202599071 = (-101820656481 : Int) * 2097202599071 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082P02LogDown = q11EdgeS001G002082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082P02LogH0 : Rat := ((634170720083739550893739468867377990425216757579285888151930291876766774847189716157247234511335913111437875669270855046305292 : Rat) / 633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385)
def q11EdgeS001G002082P02LogH1 : Rat := ((144277514488339323855565973522043047083973375613673824586222746300832967574598613467114722426178361761 : Rat) / 432220222275576552270827212161221428001068438918588188721632677476995281466507143625777509295580013955)
def q11EdgeS001G002082P02LogH2 : Rat := ((6562434677729527298493392791285666235537071019937913495863123918873909656672 : Rat) / 32756919474549557171995135974233902998251468168330748685530835933090689499585)
def q11EdgeS001G002082P02LogH3 : Rat := ((213182354221300497029577041921503338216489023665591 : Rat) / 1489540356736922933844697707986993253739342990911437)
def q11EdgeS001G002082P02LogH4 : Rat := ((48474153171827729536423700 : Rat) / 435427615413465599436241059)
def q11EdgeS001G002082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P02LogP1 : Rat := ((10367446086221807303361 : Rat) / 4398258741550157570063041)
def q11EdgeS001G002082P02LogP2 : Rat := ((107483938350715869914201626669916278681896321 : Rat) / 19344679957622375764216853350480431866744714167681)
def q11EdgeS001G002082P02LogP3 : Rat := ((1114333935985835263360267067203433070617205040447317200490796834881 : Rat) / 85082907726102745901286067465542605190263553683975970611768405021014777921)
def q11EdgeS001G002082P02LogP4 : Rat := ((11552797003380489757949847330652053239342473653840060533341225286236067157409068593335041 : Rat) / 374216642662836841792923993213178725542050596466310120105309677469259983953685838637036804584917761)
def q11EdgeS001G002082P02LogP5 : Rat := ((119773000077612082059417100126716512432378325742858613240301011005525764735105401494719898718353848981798372801 : Rat) / 1645901619825373774077097702655865410654890620048275686775790303636441455761349128800801064280712008448919552239438570571201)
def q11EdgeS001G002082P02LogP6 : Rat := ((1241740120889683602535886613780029165203268533907969039586314010117404231514182974469793403229563067404125732616544039529207578284161 : Rat) / 7239101187128514331152704922520575410169754980872313524834045404257135994785338006981329371210061406870947888974314233657496080760392901068949082241)
theorem q11EdgeS001G002082P02LogH6_exact : hsum (q11EdgeS001G002082P02LogY ^ 2) 6 0 = q11EdgeS001G002082P02LogH6 := by
  have hBridge1 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt2 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge6 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge8 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082P02LogH5_exact : hsum (q11EdgeS001G002082P02LogY ^ 2) 5 1 = q11EdgeS001G002082P02LogH5 := by
  have hBridge1 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt2 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge6 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge8 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10367446086221807303361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4398258741550157570063041 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH6)) = q11EdgeS001G002082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P02LogY ^ 2) 5 0 q11EdgeS001G002082P02LogH6 q11EdgeS001G002082P02LogH5 q11EdgeS001G002082P02LogH6_exact hBridge32
theorem q11EdgeS001G002082P02LogH4_exact : hsum (q11EdgeS001G002082P02LogY ^ 2) 4 2 = q11EdgeS001G002082P02LogH4 := by
  have hBridge1 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt2 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge6 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge8 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P02LogH4 = N3.frac (48474153171827729536423700) (435427615413465599436241059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48380846157051733270693451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10367446086221807303361 : Int) * (1 : Int) * (48380846157051733270693451 : Int) = (10367446086221807303361 : Int) * 4398258741550157570063041 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH5) = N3.frac (10367446086221807303361) (48380846157051733270693451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48380846157051733270693451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435427615413465599436241059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48380846157051733270693451 + (10367446086221807303361 : Int) * 9) * (435427615413465599436241059 : Int) = (48474153171827729536423700 : Int) * 9 * 48380846157051733270693451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH5)) = N3.frac (48474153171827729536423700) (435427615413465599436241059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435427615413465599436241059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435427615413465599436241059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48474153171827729536423700 : Int) * 435427615413465599436241059 = (48474153171827729536423700 : Int) * 435427615413465599436241059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH5)) = q11EdgeS001G002082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P02LogY ^ 2) 4 1 q11EdgeS001G002082P02LogH5 q11EdgeS001G002082P02LogH4 q11EdgeS001G002082P02LogH5_exact hBridge32
theorem q11EdgeS001G002082P02LogH3_exact : hsum (q11EdgeS001G002082P02LogY ^ 2) 3 3 = q11EdgeS001G002082P02LogH3 := by
  have hBridge1 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt2 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge6 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge8 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P02LogH3 = N3.frac (213182354221300497029577041921503338216489023665591) (1489540356736922933844697707986993253739342990911437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P02LogH4 = N3.frac (48474153171827729536423700) (435427615413465599436241059) := rfl
  have hInt19 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435427615413465599436241059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212791479533846133406385386855284750534191855844491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10367446086221807303361 : Int) * (48474153171827729536423700 : Int) * (212791479533846133406385386855284750534191855844491 : Int) = (55839241064909089027379295174083954613881117300 : Int) * 4398258741550157570063041 * 435427615413465599436241059 := rfl
  have hBridge23 : ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH4) = N3.frac (55839241064909089027379295174083954613881117300) (212791479533846133406385386855284750534191855844491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212791479533846133406385386855284750534191855844491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1489540356736922933844697707986993253739342990911437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212791479533846133406385386855284750534191855844491 + (55839241064909089027379295174083954613881117300 : Int) * 7) * (1489540356736922933844697707986993253739342990911437 : Int) = (213182354221300497029577041921503338216489023665591 : Int) * 7 * 212791479533846133406385386855284750534191855844491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH4)) = N3.frac (213182354221300497029577041921503338216489023665591) (1489540356736922933844697707986993253739342990911437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1489540356736922933844697707986993253739342990911437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1489540356736922933844697707986993253739342990911437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213182354221300497029577041921503338216489023665591 : Int) * 1489540356736922933844697707986993253739342990911437 = (213182354221300497029577041921503338216489023665591 : Int) * 1489540356736922933844697707986993253739342990911437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH4)) = q11EdgeS001G002082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P02LogY ^ 2) 3 2 q11EdgeS001G002082P02LogH4 q11EdgeS001G002082P02LogH3 q11EdgeS001G002082P02LogH4_exact hBridge32
theorem q11EdgeS001G002082P02LogH2_exact : hsum (q11EdgeS001G002082P02LogY ^ 2) 2 4 = q11EdgeS001G002082P02LogH2 := by
  have hBridge1 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt2 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge6 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge8 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P02LogH2 = N3.frac (6562434677729527298493392791285666235537071019937913495863123918873909656672) (32756919474549557171995135974233902998251468168330748685530835933090689499585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P02LogH3 = N3.frac (213182354221300497029577041921503338216489023665591) (1489540356736922933844697707986993253739342990911437) := rfl
  have hInt19 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1489540356736922933844697707986993253739342990911437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6551383894909911434399027194846780599650293633666149737106167186618137899917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10367446086221807303361 : Int) * (213182354221300497029577041921503338216489023665591 : Int) * (6551383894909911434399027194846780599650293633666149737106167186618137899917 : Int) = (2210156563923172818873119287777127177355477254352751751391346451154351351 : Int) * 4398258741550157570063041 * 1489540356736922933844697707986993253739342990911437 := rfl
  have hBridge23 : ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH3) = N3.frac (2210156563923172818873119287777127177355477254352751751391346451154351351) (6551383894909911434399027194846780599650293633666149737106167186618137899917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6551383894909911434399027194846780599650293633666149737106167186618137899917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32756919474549557171995135974233902998251468168330748685530835933090689499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6551383894909911434399027194846780599650293633666149737106167186618137899917 + (2210156563923172818873119287777127177355477254352751751391346451154351351 : Int) * 5) * (32756919474549557171995135974233902998251468168330748685530835933090689499585 : Int) = (6562434677729527298493392791285666235537071019937913495863123918873909656672 : Int) * 5 * 6551383894909911434399027194846780599650293633666149737106167186618137899917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH3)) = N3.frac (6562434677729527298493392791285666235537071019937913495863123918873909656672) (32756919474549557171995135974233902998251468168330748685530835933090689499585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32756919474549557171995135974233902998251468168330748685530835933090689499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32756919474549557171995135974233902998251468168330748685530835933090689499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6562434677729527298493392791285666235537071019937913495863123918873909656672 : Int) * 32756919474549557171995135974233902998251468168330748685530835933090689499585 = (6562434677729527298493392791285666235537071019937913495863123918873909656672 : Int) * 32756919474549557171995135974233902998251468168330748685530835933090689499585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH3)) = q11EdgeS001G002082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P02LogY ^ 2) 2 3 q11EdgeS001G002082P02LogH3 q11EdgeS001G002082P02LogH2 q11EdgeS001G002082P02LogH3_exact hBridge32
theorem q11EdgeS001G002082P02LogH1_exact : hsum (q11EdgeS001G002082P02LogY ^ 2) 1 5 = q11EdgeS001G002082P02LogH1 := by
  have hBridge1 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt2 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge6 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge8 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P02LogH1 = N3.frac (144277514488339323855565973522043047083973375613673824586222746300832967574598613467114722426178361761) (432220222275576552270827212161221428001068438918588188721632677476995281466507143625777509295580013955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P02LogH2 = N3.frac (6562434677729527298493392791285666235537071019937913495863123918873909656672) (32756919474549557171995135974233902998251468168330748685530835933090689499585) := rfl
  have hInt19 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32756919474549557171995135974233902998251468168330748685530835933090689499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144073407425192184090275737387073809333689479639529396240544225825665093822169047875259169765193337985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10367446086221807303361 : Int) * (6562434677729527298493392791285666235537071019937913495863123918873909656672 : Int) * (144073407425192184090275737387073809333689479639529396240544225825665093822169047875259169765193337985 : Int) = (68035687715713255096745378323079250094631991381476115226173491722624584143188530618517553661674592 : Int) * 4398258741550157570063041 * 32756919474549557171995135974233902998251468168330748685530835933090689499585 := rfl
  have hBridge23 : ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH2) = N3.frac (68035687715713255096745378323079250094631991381476115226173491722624584143188530618517553661674592) (144073407425192184090275737387073809333689479639529396240544225825665093822169047875259169765193337985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144073407425192184090275737387073809333689479639529396240544225825665093822169047875259169765193337985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (432220222275576552270827212161221428001068438918588188721632677476995281466507143625777509295580013955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144073407425192184090275737387073809333689479639529396240544225825665093822169047875259169765193337985 + (68035687715713255096745378323079250094631991381476115226173491722624584143188530618517553661674592 : Int) * 3) * (432220222275576552270827212161221428001068438918588188721632677476995281466507143625777509295580013955 : Int) = (144277514488339323855565973522043047083973375613673824586222746300832967574598613467114722426178361761 : Int) * 3 * 144073407425192184090275737387073809333689479639529396240544225825665093822169047875259169765193337985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH2)) = N3.frac (144277514488339323855565973522043047083973375613673824586222746300832967574598613467114722426178361761) (432220222275576552270827212161221428001068438918588188721632677476995281466507143625777509295580013955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432220222275576552270827212161221428001068438918588188721632677476995281466507143625777509295580013955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (432220222275576552270827212161221428001068438918588188721632677476995281466507143625777509295580013955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144277514488339323855565973522043047083973375613673824586222746300832967574598613467114722426178361761 : Int) * 432220222275576552270827212161221428001068438918588188721632677476995281466507143625777509295580013955 = (144277514488339323855565973522043047083973375613673824586222746300832967574598613467114722426178361761 : Int) * 432220222275576552270827212161221428001068438918588188721632677476995281466507143625777509295580013955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH2)) = q11EdgeS001G002082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P02LogY ^ 2) 1 4 q11EdgeS001G002082P02LogH2 q11EdgeS001G002082P02LogH1 q11EdgeS001G002082P02LogH2_exact hBridge32
theorem q11EdgeS001G002082P02LogH0_exact : hsum (q11EdgeS001G002082P02LogY ^ 2) 0 6 = q11EdgeS001G002082P02LogH0 := by
  have hBridge1 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt2 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge6 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge8 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P02LogH0 = N3.frac (634170720083739550893739468867377990425216757579285888151930291876766774847189716157247234511335913111437875669270855046305292) (633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P02LogH1 = N3.frac (144277514488339323855565973522043047083973375613673824586222746300832967574598613467114722426178361761) (432220222275576552270827212161221428001068438918588188721632677476995281466507143625777509295580013955) := rfl
  have hInt19 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432220222275576552270827212161221428001068438918588188721632677476995281466507143625777509295580013955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10367446086221807303361 : Int) * (144277514488339323855565973522043047083973375613673824586222746300832967574598613467114722426178361761 : Int) * (633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 : Int) = (498596450970647874056853344869807323083868860699748743251024976736814379070301568938824763261789858603848057087005376392907 : Int) * 4398258741550157570063041 * 432220222275576552270827212161221428001068438918588188721632677476995281466507143625777509295580013955 := rfl
  have hBridge23 : ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH1) = N3.frac (498596450970647874056853344869807323083868860699748743251024976736814379070301568938824763261789858603848057087005376392907) (633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 + (498596450970647874056853344869807323083868860699748743251024976736814379070301568938824763261789858603848057087005376392907 : Int) * 1) * (633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 : Int) = (634170720083739550893739468867377990425216757579285888151930291876766774847189716157247234511335913111437875669270855046305292 : Int) * 1 * 633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH1)) = N3.frac (634170720083739550893739468867377990425216757579285888151930291876766774847189716157247234511335913111437875669270855046305292) (633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (634170720083739550893739468867377990425216757579285888151930291876766774847189716157247234511335913111437875669270855046305292 : Int) * 633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 = (634170720083739550893739468867377990425216757579285888151930291876766774847189716157247234511335913111437875669270855046305292 : Int) * 633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P02LogY ^ 2) * q11EdgeS001G002082P02LogH1)) = q11EdgeS001G002082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P02LogY ^ 2) 0 5 q11EdgeS001G002082P02LogH1 q11EdgeS001G002082P02LogH0 q11EdgeS001G002082P02LogH1_exact hBridge32
theorem q11EdgeS001G002082P02LogP0_exact : (q11EdgeS001G002082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P02LogP0 := by
  have hBridge1 : q11EdgeS001G002082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082P02LogP1_exact : (q11EdgeS001G002082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P02LogP1 := by
  have hBridge1 : q11EdgeS001G002082P02LogP1 = N3.frac (10367446086221807303361) (4398258741550157570063041) := rfl
  have hBridge2 : q11EdgeS001G002082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt4 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge8 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge10 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10367446086221807303361 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 1 * 4398258741550157570063041 := rfl
  have hBridge15 : (q11EdgeS001G002082P02LogP0 * (q11EdgeS001G002082P02LogY ^ 2)) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10367446086221807303361 : Int) * 4398258741550157570063041 = (10367446086221807303361 : Int) * 4398258741550157570063041 := rfl
  have hBridge19 : (q11EdgeS001G002082P02LogP0 * (q11EdgeS001G002082P02LogY ^ 2)) = q11EdgeS001G002082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P02LogY ^ 2) 0 q11EdgeS001G002082P02LogP0 q11EdgeS001G002082P02LogP1 q11EdgeS001G002082P02LogP0_exact hBridge19
theorem q11EdgeS001G002082P02LogP2_exact : (q11EdgeS001G002082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P02LogP2 := by
  have hBridge1 : q11EdgeS001G002082P02LogP2 = N3.frac (107483938350715869914201626669916278681896321) (19344679957622375764216853350480431866744714167681) := rfl
  have hBridge2 : q11EdgeS001G002082P02LogP1 = N3.frac (10367446086221807303361) (4398258741550157570063041) := rfl
  have hBridge3 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt4 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge8 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge10 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge9.trans hBridge8
  have hInt11 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19344679957622375764216853350480431866744714167681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10367446086221807303361 : Int) * (10367446086221807303361 : Int) * (19344679957622375764216853350480431866744714167681 : Int) = (107483938350715869914201626669916278681896321 : Int) * 4398258741550157570063041 * 4398258741550157570063041 := rfl
  have hBridge15 : (q11EdgeS001G002082P02LogP1 * (q11EdgeS001G002082P02LogY ^ 2)) = N3.frac (107483938350715869914201626669916278681896321) (19344679957622375764216853350480431866744714167681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19344679957622375764216853350480431866744714167681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19344679957622375764216853350480431866744714167681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107483938350715869914201626669916278681896321 : Int) * 19344679957622375764216853350480431866744714167681 = (107483938350715869914201626669916278681896321 : Int) * 19344679957622375764216853350480431866744714167681 := rfl
  have hBridge19 : (q11EdgeS001G002082P02LogP1 * (q11EdgeS001G002082P02LogY ^ 2)) = q11EdgeS001G002082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P02LogY ^ 2) 1 q11EdgeS001G002082P02LogP1 q11EdgeS001G002082P02LogP2 q11EdgeS001G002082P02LogP1_exact hBridge19
theorem q11EdgeS001G002082P02LogP3_exact : (q11EdgeS001G002082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P02LogP3 := by
  have hBridge1 : q11EdgeS001G002082P02LogP3 = N3.frac (1114333935985835263360267067203433070617205040447317200490796834881) (85082907726102745901286067465542605190263553683975970611768405021014777921) := rfl
  have hBridge2 : q11EdgeS001G002082P02LogP2 = N3.frac (107483938350715869914201626669916278681896321) (19344679957622375764216853350480431866744714167681) := rfl
  have hBridge3 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt4 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge8 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge10 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge9.trans hBridge8
  have hInt11 : (19344679957622375764216853350480431866744714167681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85082907726102745901286067465542605190263553683975970611768405021014777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107483938350715869914201626669916278681896321 : Int) * (10367446086221807303361 : Int) * (85082907726102745901286067465542605190263553683975970611768405021014777921 : Int) = (1114333935985835263360267067203433070617205040447317200490796834881 : Int) * 19344679957622375764216853350480431866744714167681 * 4398258741550157570063041 := rfl
  have hBridge15 : (q11EdgeS001G002082P02LogP2 * (q11EdgeS001G002082P02LogY ^ 2)) = N3.frac (1114333935985835263360267067203433070617205040447317200490796834881) (85082907726102745901286067465542605190263553683975970611768405021014777921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85082907726102745901286067465542605190263553683975970611768405021014777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85082907726102745901286067465542605190263553683975970611768405021014777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1114333935985835263360267067203433070617205040447317200490796834881 : Int) * 85082907726102745901286067465542605190263553683975970611768405021014777921 = (1114333935985835263360267067203433070617205040447317200490796834881 : Int) * 85082907726102745901286067465542605190263553683975970611768405021014777921 := rfl
  have hBridge19 : (q11EdgeS001G002082P02LogP2 * (q11EdgeS001G002082P02LogY ^ 2)) = q11EdgeS001G002082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P02LogY ^ 2) 2 q11EdgeS001G002082P02LogP2 q11EdgeS001G002082P02LogP3 q11EdgeS001G002082P02LogP2_exact hBridge19
theorem q11EdgeS001G002082P02LogP4_exact : (q11EdgeS001G002082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P02LogP4 := by
  have hBridge1 : q11EdgeS001G002082P02LogP4 = N3.frac (11552797003380489757949847330652053239342473653840060533341225286236067157409068593335041) (374216642662836841792923993213178725542050596466310120105309677469259983953685838637036804584917761) := rfl
  have hBridge2 : q11EdgeS001G002082P02LogP3 = N3.frac (1114333935985835263360267067203433070617205040447317200490796834881) (85082907726102745901286067465542605190263553683975970611768405021014777921) := rfl
  have hBridge3 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt4 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge8 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge10 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge9.trans hBridge8
  have hInt11 : (85082907726102745901286067465542605190263553683975970611768405021014777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (374216642662836841792923993213178725542050596466310120105309677469259983953685838637036804584917761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1114333935985835263360267067203433070617205040447317200490796834881 : Int) * (10367446086221807303361 : Int) * (374216642662836841792923993213178725542050596466310120105309677469259983953685838637036804584917761 : Int) = (11552797003380489757949847330652053239342473653840060533341225286236067157409068593335041 : Int) * 85082907726102745901286067465542605190263553683975970611768405021014777921 * 4398258741550157570063041 := rfl
  have hBridge15 : (q11EdgeS001G002082P02LogP3 * (q11EdgeS001G002082P02LogY ^ 2)) = N3.frac (11552797003380489757949847330652053239342473653840060533341225286236067157409068593335041) (374216642662836841792923993213178725542050596466310120105309677469259983953685838637036804584917761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (374216642662836841792923993213178725542050596466310120105309677469259983953685838637036804584917761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (374216642662836841792923993213178725542050596466310120105309677469259983953685838637036804584917761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11552797003380489757949847330652053239342473653840060533341225286236067157409068593335041 : Int) * 374216642662836841792923993213178725542050596466310120105309677469259983953685838637036804584917761 = (11552797003380489757949847330652053239342473653840060533341225286236067157409068593335041 : Int) * 374216642662836841792923993213178725542050596466310120105309677469259983953685838637036804584917761 := rfl
  have hBridge19 : (q11EdgeS001G002082P02LogP3 * (q11EdgeS001G002082P02LogY ^ 2)) = q11EdgeS001G002082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P02LogY ^ 2) 3 q11EdgeS001G002082P02LogP3 q11EdgeS001G002082P02LogP4 q11EdgeS001G002082P02LogP3_exact hBridge19
theorem q11EdgeS001G002082P02LogP5_exact : (q11EdgeS001G002082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P02LogP5 := by
  have hBridge1 : q11EdgeS001G002082P02LogP5 = N3.frac (119773000077612082059417100126716512432378325742858613240301011005525764735105401494719898718353848981798372801) (1645901619825373774077097702655865410654890620048275686775790303636441455761349128800801064280712008448919552239438570571201) := rfl
  have hBridge2 : q11EdgeS001G002082P02LogP4 = N3.frac (11552797003380489757949847330652053239342473653840060533341225286236067157409068593335041) (374216642662836841792923993213178725542050596466310120105309677469259983953685838637036804584917761) := rfl
  have hBridge3 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt4 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge8 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge10 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge9.trans hBridge8
  have hInt11 : (374216642662836841792923993213178725542050596466310120105309677469259983953685838637036804584917761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645901619825373774077097702655865410654890620048275686775790303636441455761349128800801064280712008448919552239438570571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11552797003380489757949847330652053239342473653840060533341225286236067157409068593335041 : Int) * (10367446086221807303361 : Int) * (1645901619825373774077097702655865410654890620048275686775790303636441455761349128800801064280712008448919552239438570571201 : Int) = (119773000077612082059417100126716512432378325742858613240301011005525764735105401494719898718353848981798372801 : Int) * 374216642662836841792923993213178725542050596466310120105309677469259983953685838637036804584917761 * 4398258741550157570063041 := rfl
  have hBridge15 : (q11EdgeS001G002082P02LogP4 * (q11EdgeS001G002082P02LogY ^ 2)) = N3.frac (119773000077612082059417100126716512432378325742858613240301011005525764735105401494719898718353848981798372801) (1645901619825373774077097702655865410654890620048275686775790303636441455761349128800801064280712008448919552239438570571201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645901619825373774077097702655865410654890620048275686775790303636441455761349128800801064280712008448919552239438570571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645901619825373774077097702655865410654890620048275686775790303636441455761349128800801064280712008448919552239438570571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119773000077612082059417100126716512432378325742858613240301011005525764735105401494719898718353848981798372801 : Int) * 1645901619825373774077097702655865410654890620048275686775790303636441455761349128800801064280712008448919552239438570571201 = (119773000077612082059417100126716512432378325742858613240301011005525764735105401494719898718353848981798372801 : Int) * 1645901619825373774077097702655865410654890620048275686775790303636441455761349128800801064280712008448919552239438570571201 := rfl
  have hBridge19 : (q11EdgeS001G002082P02LogP4 * (q11EdgeS001G002082P02LogY ^ 2)) = q11EdgeS001G002082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P02LogY ^ 2) 4 q11EdgeS001G002082P02LogP4 q11EdgeS001G002082P02LogP5 q11EdgeS001G002082P02LogP4_exact hBridge19
theorem q11EdgeS001G002082P02LogP6_exact : (q11EdgeS001G002082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P02LogP6 := by
  have hBridge1 : q11EdgeS001G002082P02LogP6 = N3.frac (1241740120889683602535886613780029165203268533907969039586314010117404231514182974469793403229563067404125732616544039529207578284161) (7239101187128514331152704922520575410169754980872313524834045404257135994785338006981329371210061406870947888974314233657496080760392901068949082241) := rfl
  have hBridge2 : q11EdgeS001G002082P02LogP5 = N3.frac (119773000077612082059417100126716512432378325742858613240301011005525764735105401494719898718353848981798372801) (1645901619825373774077097702655865410654890620048275686775790303636441455761349128800801064280712008448919552239438570571201) := rfl
  have hBridge3 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hInt4 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge8 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge10 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge9.trans hBridge8
  have hInt11 : (1645901619825373774077097702655865410654890620048275686775790303636441455761349128800801064280712008448919552239438570571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7239101187128514331152704922520575410169754980872313524834045404257135994785338006981329371210061406870947888974314233657496080760392901068949082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119773000077612082059417100126716512432378325742858613240301011005525764735105401494719898718353848981798372801 : Int) * (10367446086221807303361 : Int) * (7239101187128514331152704922520575410169754980872313524834045404257135994785338006981329371210061406870947888974314233657496080760392901068949082241 : Int) = (1241740120889683602535886613780029165203268533907969039586314010117404231514182974469793403229563067404125732616544039529207578284161 : Int) * 1645901619825373774077097702655865410654890620048275686775790303636441455761349128800801064280712008448919552239438570571201 * 4398258741550157570063041 := rfl
  have hBridge15 : (q11EdgeS001G002082P02LogP5 * (q11EdgeS001G002082P02LogY ^ 2)) = N3.frac (1241740120889683602535886613780029165203268533907969039586314010117404231514182974469793403229563067404125732616544039529207578284161) (7239101187128514331152704922520575410169754980872313524834045404257135994785338006981329371210061406870947888974314233657496080760392901068949082241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7239101187128514331152704922520575410169754980872313524834045404257135994785338006981329371210061406870947888974314233657496080760392901068949082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7239101187128514331152704922520575410169754980872313524834045404257135994785338006981329371210061406870947888974314233657496080760392901068949082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1241740120889683602535886613780029165203268533907969039586314010117404231514182974469793403229563067404125732616544039529207578284161 : Int) * 7239101187128514331152704922520575410169754980872313524834045404257135994785338006981329371210061406870947888974314233657496080760392901068949082241 = (1241740120889683602535886613780029165203268533907969039586314010117404231514182974469793403229563067404125732616544039529207578284161 : Int) * 7239101187128514331152704922520575410169754980872313524834045404257135994785338006981329371210061406870947888974314233657496080760392901068949082241 := rfl
  have hBridge19 : (q11EdgeS001G002082P02LogP5 * (q11EdgeS001G002082P02LogY ^ 2)) = q11EdgeS001G002082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P02LogY ^ 2) 5 q11EdgeS001G002082P02LogP5 q11EdgeS001G002082P02LogP6 q11EdgeS001G002082P02LogP5_exact hBridge19
def q11EdgeS001G002082P02LogPositive : QI := ⟨((1417398642911 : Rat) / 1099511627776), ((1417398642913 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082P02LogPositive_exact : logPos q11EdgeS001G002082P02LogArgument q11EdgeS001G002082P02LogK = q11EdgeS001G002082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082P02LogArgument q11EdgeS001G002082P02LogK q11EdgeS001G002082P02LogDown q11EdgeS001G002082P02LogUp q11EdgeS001G002082P02LogY q11EdgeS001G002082P02LogH0 q11EdgeS001G002082P02LogP6 q11EdgeS001G002082P02LogPositive
    q11EdgeS001G002082P02LogDown_exact q11EdgeS001G002082P02LogUp_exact q11EdgeS001G002082P02LogY_exact q11EdgeS001G002082P02LogH0_exact q11EdgeS001G002082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P02LogDown = N3.frac (997690971295) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082P02LogUp = N3.frac (31177842853) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G002082P02LogY = N3.frac (-101820656481) (2097202599071) := rfl
  have hBridge7 : q11EdgeS001G002082P02LogH0 = N3.frac (634170720083739550893739468867377990425216757579285888151930291876766774847189716157247234511335913111437875669270855046305292) (633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385) := rfl
  have hBridge8 : q11EdgeS001G002082P02LogP6 = N3.frac (1241740120889683602535886613780029165203268533907969039586314010117404231514182974469793403229563067404125732616544039529207578284161) (7239101187128514331152704922520575410169754980872313524834045404257135994785338006981329371210061406870947888974314233657496080760392901068949082241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (997690971295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997690971294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2097202599071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097202599070 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101820656481 : Int) * 1 < (0 : Int) * 2097202599071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101820656480 rfl
  have hBridge16 : q11EdgeS001G002082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G002082P02LogY) = N3.frac (101820656481) (2097202599071) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101820656481) (2097202599071))
  have hInt18 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101820656481 : Int) * (634170720083739550893739468867377990425216757579285888151930291876766774847189716157247234511335913111437875669270855046305292 : Int) * (1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335 : Int) = (-64571679039954852365424662993056688510266102593445121538808682186242334566669975357082966043765981909318179810493215699414996484984397452 : Int) * 2097202599071 * 633672123632768903019682615522508183102132888718586139408679266900029960468119414588308409748074123252834027612183849669912385 := rfl
  have hBridge22 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogH0) = N3.frac (-64571679039954852365424662993056688510266102593445121538808682186242334566669975357082966043765981909318179810493215699414996484984397452) (1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64571679039954852365424662993056688510266102593445121538808682186242334566669975357082966043765981909318179810493215699414996484984397452 : Int) * (1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335 : Int) = (-129143358079909704730849325986113377020532205186890243077617364372484669133339950714165932087531963818636359620986431398829992969968794904 : Int) * 1 * 1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogH0)) = N3.frac (-129143358079909704730849325986113377020532205186890243077617364372484669133339950714165932087531963818636359620986431398829992969968794904) (1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7239101187128514331152704922520575410169754980872313524834045404257135994785338006981329371210061406870947888974314233657496080760392901068949082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15181861824583881786588323946902086430682462031200663815066745325755288496262517970964483100272450942795262730238332555186370366992692110116937789450385329198111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101820656481 : Int) * (1241740120889683602535886613780029165203268533907969039586314010117404231514182974469793403229563067404125732616544039529207578284161 : Int) * (15181861824583881786588323946902086430682462031200663815066745325755288496262517970964483100272450942795262730238332555186370366992692110116937789450385329198111 : Int) = (126434794287783886190585051376462670528323203929439816048101569173161774736421419122867627221277257069880134622881587946311529794613472584297441 : Int) * 2097202599071 * 7239101187128514331152704922520575410169754980872313524834045404257135994785338006981329371210061406870947888974314233657496080760392901068949082241 := rfl
  have hBridge32 : ((-q11EdgeS001G002082P02LogY) * q11EdgeS001G002082P02LogP6) = N3.frac (126434794287783886190585051376462670528323203929439816048101569173161774736421419122867627221277257069880134622881587946311529794613472584297441) (15181861824583881786588323946902086430682462031200663815066745325755288496262517970964483100272450942795262730238332555186370366992692110116937789450385329198111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2097202599071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101820656481 : Int) * (-101820656481 : Int) * (4398258741550157570063041 : Int) = (10367446086221807303361 : Int) * 2097202599071 * 2097202599071 := rfl
  have hBridge37 : (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) = N3.frac (10367446086221807303361) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G002082P02LogY ^ 2) = (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogY) := pow_two q11EdgeS001G002082P02LogY
  have hBridge39 : (q11EdgeS001G002082P02LogY ^ 2) = N3.frac (10367446086221807303361) (4398258741550157570063041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4398258741550157570063041 - (10367446086221807303361 : Int) * 1) * (4398258741550157570063041 : Int) = (4387891295463935762759680 : Int) * 1 * 4398258741550157570063041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G002082P02LogY ^ 2)) = N3.frac (4387891295463935762759680) (4398258741550157570063041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15181861824583881786588323946902086430682462031200663815066745325755288496262517970964483100272450942795262730238332555186370366992692110116937789450385329198111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4398258741550157570063041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15146075586619316717832611286142415830107233153419766967511431335011996742750774318545055496595216198335028898145837910435128226416810012530962634231740922593280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4387891295463935762759680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (126434794287783886190585051376462670528323203929439816048101569173161774736421419122867627221277257069880134622881587946311529794613472584297441 : Int) * 4398258741550157570063041 * (15146075586619316717832611286142415830107233153419766967511431335011996742750774318545055496595216198335028898145837910435128226416810012530962634231740922593280 : Int) = (126434794287783886190585051376462670528323203929439816048101569173161774736421419122867627221277257069880134622881587946311529794613472584297441 : Int) * 15181861824583881786588323946902086430682462031200663815066745325755288496262517970964483100272450942795262730238332555186370366992692110116937789450385329198111 * (4387891295463935762759680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G002082P02LogY) * q11EdgeS001G002082P02LogP6) / ((1 : Rat) - (q11EdgeS001G002082P02LogY ^ 2))) = N3.frac (126434794287783886190585051376462670528323203929439816048101569173161774736421419122867627221277257069880134622881587946311529794613472584297441) (15146075586619316717832611286142415830107233153419766967511431335011996742750774318545055496595216198335028898145837910435128226416810012530962634231740922593280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15146075586619316717832611286142415830107233153419766967511431335011996742750774318545055496595216198335028898145837910435128226416810012530962634231740922593280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7573037793309658358916305643071207915053616576709883483755715667505998371375387159272527748297608099167514449072918955217564113208405006265481317115870461296640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (126434794287783886190585051376462670528323203929439816048101569173161774736421419122867627221277257069880134622881587946311529794613472584297441 : Int) * (7573037793309658358916305643071207915053616576709883483755715667505998371375387159272527748297608099167514449072918955217564113208405006265481317115870461296640 : Int) = (126434794287783886190585051376462670528323203929439816048101569173161774736421419122867627221277257069880134622881587946311529794613472584297441 : Int) * 1 * 15146075586619316717832611286142415830107233153419766967511431335011996742750774318545055496595216198335028898145837910435128226416810012530962634231740922593280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G002082P02LogY) * q11EdgeS001G002082P02LogP6) / ((1 : Rat) - (q11EdgeS001G002082P02LogY ^ 2)))) = N3.frac (126434794287783886190585051376462670528323203929439816048101569173161774736421419122867627221277257069880134622881587946311529794613472584297441) (7573037793309658358916305643071207915053616576709883483755715667505998371375387159272527748297608099167514449072918955217564113208405006265481317115870461296640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G002082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G002082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G002082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G002082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((31177842853 : Int) * 1099511627776 - (997690971295 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G002082P02LogUp - q11EdgeS001G002082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997690971295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (997690971295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (997690971295 : Int) = (1 : Int) * 1099511627776 * (997690971295 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G002082P02LogUp - q11EdgeS001G002082P02LogDown) / q11EdgeS001G002082P02LogDown) = N3.frac (1) (997690971295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7573037793309658358916305643071207915053616576709883483755715667505998371375387159272527748297608099167514449072918955217564113208405006265481317115870461296640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (583123910084843693636555534516483009459128476406661028249190106397961874595904811263984636618915823635898612578614759551752436717047185482442061417922025519841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-129143358079909704730849325986113377020532205186890243077617364372484669133339950714165932087531963818636359620986431398829992969968794904 : Int) * 7573037793309658358916305643071207915053616576709883483755715667505998371375387159272527748297608099167514449072918955217564113208405006265481317115870461296640 - (126434794287783886190585051376462670528323203929439816048101569173161774736421419122867627221277257069880134622881587946311529794613472584297441 : Int) * 1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335) * (583123910084843693636555534516483009459128476406661028249190106397961874595904811263984636618915823635898612578614759551752436717047185482442061417922025519841280 : Int) = (-56666701678581802746545506906632393611042138623451036104345645110848339119513051352316737672377011633812936915671557703115449987620788114282018757180874086970029 : Int) * 1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335 * 7573037793309658358916305643071207915053616576709883483755715667505998371375387159272527748297608099167514449072918955217564113208405006265481317115870461296640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P02LogY) * q11EdgeS001G002082P02LogP6) / ((1 : Rat) - (q11EdgeS001G002082P02LogY ^ 2))))) = N3.frac (-56666701678581802746545506906632393611042138623451036104345645110848339119513051352316737672377011633812936915671557703115449987620788114282018757180874086970029) (583123910084843693636555534516483009459128476406661028249190106397961874595904811263984636618915823635898612578614759551752436717047185482442061417922025519841280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G002082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (583123910084843693636555534516483009459128476406661028249190106397961874595904811263984636618915823635898612578614759551752436717047185482442061417922025519841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (55611029633030289996772340251587201066887710228601553749960909499927699527349930883787597333804685939397679574834323840308421775536268757099348203460886528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-56666701678581802746545506906632393611042138623451036104345645110848339119513051352316737672377011633812936915671557703115449987620788114282018757180874086970029 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 583123910084843693636555534516483009459128476406661028249190106397961874595904811263984636618915823635898612578614759551752436717047185482442061417922025519841280) * (55611029633030289996772340251587201066887710228601553749960909499927699527349930883787597333804685939397679574834323840308421775536268757099348203460886528000000000000000000000 : Int) = (71689098997709191107291860383144170272049534146397235761897512581072081274141396905646913334623069040986467589917034265001485891187361696064251510655217534430440732665499840227 : Int) * 583123910084843693636555534516483009459128476406661028249190106397961874595904811263984636618915823635898612578614759551752436717047185482442061417922025519841280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P02LogY) * q11EdgeS001G002082P02LogP6) / ((1 : Rat) - (q11EdgeS001G002082P02LogY ^ 2))))) + ((q11EdgeS001G002082P02LogK : Rat) * L2.lo)) = N3.frac (71689098997709191107291860383144170272049534146397235761897512581072081274141396905646913334623069040986467589917034265001485891187361696064251510655217534430440732665499840227) (55611029633030289996772340251587201066887710228601553749960909499927699527349930883787597333804685939397679574834323840308421775536268757099348203460886528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7573037793309658358916305643071207915053616576709883483755715667505998371375387159272527748297608099167514449072918955217564113208405006265481317115870461296640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (116624782016968738727311106903296601891825695281332205649838021279592374919180962252796927323783164727179722515722951910350487343409437096488412283584405103968256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-129143358079909704730849325986113377020532205186890243077617364372484669133339950714165932087531963818636359620986431398829992969968794904 : Int) * 7573037793309658358916305643071207915053616576709883483755715667505998371375387159272527748297608099167514449072918955217564113208405006265481317115870461296640 + (126434794287783886190585051376462670528323203929439816048101569173161774736421419122867627221277257069880134622881587946311529794613472584297441 : Int) * 1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335) * (116624782016968738727311106903296601891825695281332205649838021279592374919180962252796927323783164727179722515722951910350487343409437096488412283584405103968256 : Int) = (-11333340335716356655117437317582784052188845329639954948514447995423333542374279737080685652695693342439668967794793788314943612771248876461286077341219221032823 : Int) * 1328938824641482985757183921543319370302659057664248066272278097598173734221509420110195390372987883622603119574860949554030599250852394335 * 7573037793309658358916305643071207915053616576709883483755715667505998371375387159272527748297608099167514449072918955217564113208405006265481317115870461296640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P02LogY) * q11EdgeS001G002082P02LogP6) / ((1 : Rat) - (q11EdgeS001G002082P02LogY ^ 2))))) = N3.frac (-11333340335716356655117437317582784052188845329639954948514447995423333542374279737080685652695693342439668967794793788314943612771248876461286077341219221032823) (116624782016968738727311106903296601891825695281332205649838021279592374919180962252796927323783164727179722515722951910350487343409437096488412283584405103968256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (116624782016968738727311106903296601891825695281332205649838021279592374919180962252796927323783164727179722515722951910350487343409437096488412283584405103968256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997690971295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (583123910084843693636555534516483009459128476406661028249190106397961874595904811263984636618915823635898612578614759551752436717047185482442061417922025519841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11333340335716356655117437317582784052188845329639954948514447995423333542374279737080685652695693342439668967794793788314943612771248876461286077341219221032823 : Int) * 997690971295 + (1 : Int) * 116624782016968738727311106903296601891825695281332205649838021279592374919180962252796927323783164727179722515722951910350487343409437096488412283584405103968256) * (583123910084843693636555534516483009459128476406661028249190106397961874595904811263984636618915823635898612578614759551752436717047185482442061417922025519841280 : Int) = (-56666701677997309799468674117000124293959462586223891552862812921186230585665830446011932176015635207013378571892923498506649691163040700128823409805782948744531 : Int) * 116624782016968738727311106903296601891825695281332205649838021279592374919180962252796927323783164727179722515722951910350487343409437096488412283584405103968256 * 997690971295 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P02LogY) * q11EdgeS001G002082P02LogP6) / ((1 : Rat) - (q11EdgeS001G002082P02LogY ^ 2))))) + ((q11EdgeS001G002082P02LogUp - q11EdgeS001G002082P02LogDown) / q11EdgeS001G002082P02LogDown)) = N3.frac (-56666701677997309799468674117000124293959462586223891552862812921186230585665830446011932176015635207013378571892923498506649691163040700128823409805782948744531) (583123910084843693636555534516483009459128476406661028249190106397961874595904811263984636618915823635898612578614759551752436717047185482442061417922025519841280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G002082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (583123910084843693636555534516483009459128476406661028249190106397961874595904811263984636618915823635898612578614759551752436717047185482442061417922025519841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (55611029633030289996772340251587201066887710228601553749960909499927699527349930883787597333804685939397679574834323840308421775536268757099348203460886528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-56666701677997309799468674117000124293959462586223891552862812921186230585665830446011932176015635207013378571892923498506649691163040700128823409805782948744531 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 583123910084843693636555534516483009459128476406661028249190106397961874595904811263984636618915823635898612578614759551752436717047185482442061417922025519841280) * (55611029633030289996772340251587201066887710228601553749960909499927699527349930883787597333804685939397679574834323840308421775536268757099348203460886528000000000000000000000 : Int) = (71689098997764932698577859739395119817371550586432112639720492426355153802059793008466425629921949241308382989183893877645738431929756804597796072118495876600238832453769269533 : Int) * 583123910084843693636555534516483009459128476406661028249190106397961874595904811263984636618915823635898612578614759551752436717047185482442061417922025519841280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P02LogY) * q11EdgeS001G002082P02LogP6) / ((1 : Rat) - (q11EdgeS001G002082P02LogY ^ 2))))) + ((q11EdgeS001G002082P02LogUp - q11EdgeS001G002082P02LogDown) / q11EdgeS001G002082P02LogDown)) + ((q11EdgeS001G002082P02LogK : Rat) * L2.hi)) = N3.frac (71689098997764932698577859739395119817371550586432112639720492426355153802059793008466425629921949241308382989183893877645738431929756804597796072118495876600238832453769269533) (55611029633030289996772340251587201066887710228601553749960909499927699527349930883787597333804685939397679574834323840308421775536268757099348203460886528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (55611029633030289996772340251587201066887710228601553749960909499927699527349930883787597333804685939397679574834323840308421775536268757099348203460886528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417398642911 : Int) * 55611029633030289996772340251587201066887710228601553749960909499927699527349930883787597333804685939397679574834323840308421775536268757099348203460886528000000000000000000000 ≤ (71689098997709191107291860383144170272049534146397235761897512581072081274141396905646913334623069040986467589917034265001485891187361696064251510655217534430440732665499840227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25503427472843630164934582722560228563663515930157472003194286235407245624139854353327105821028022465351910586700594948805676265292510775478761332828612010137784644656695345152 rfl
  have hInt115 : (71689098997709191107291860383144170272049534146397235761897512581072081274141396905646913334623069040986467589917034265001485891187361696064251510655217534430440732665499840227 : Int) * 1099511627776 < ((1417398642911 : Int)+1) * 55611029633030289996772340251587201066887710228601553749960909499927699527349930883787597333804685939397679574834323840308421775536268757099348203460886528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30107602160186659831837757529026972503224194298444081746766623264520453903210076530460491512776663474045768988133728891502745510243757981620586870632274517862215355343304654847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P02LogY) * q11EdgeS001G002082P02LogP6) / ((1 : Rat) - (q11EdgeS001G002082P02LogY ^ 2))))) + ((q11EdgeS001G002082P02LogK : Rat) * L2.lo))) = N3.frac (1417398642911) 1099511627776 := root129_rdn_cert (1417398642911 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (55611029633030289996772340251587201066887710228601553749960909499927699527349930883787597333804685939397679574834323840308421775536268757099348203460886528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417398642913 : Int)-1) * 55611029633030289996772340251587201066887710228601553749960909499927699527349930883787597333804685939397679574834323840308421775536268757099348203460886528000000000000000000000 < (71689098997764932698577859739395119817371550586432112639720492426355153802059793008466425629921949241308382989183893877645738431929756804597796072118495876600238832453769269533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31180925609506989518531897793630409570155975848445163119265087405702450003006550408057269973189496380020000722021213790991859766414011091900663577849137965609585810955313348607 rfl
  have hInt119 : (71689098997764932698577859739395119817371550586432112639720492426355153802059793008466425629921949241308382989183893877645738431929756804597796072118495876600238832453769269533 : Int) * 1099511627776 ≤ (1417398642913 : Int) * 55611029633030289996772340251587201066887710228601553749960909499927699527349930883787597333804685939397679574834323840308421775536268757099348203460886528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24430104023523300478240442457956791496731734380156390630695822094225249524343380475730327360615189559377678852813110049316562009122257665198684625611748562390414189044686651392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P02LogY) * q11EdgeS001G002082P02LogP6) / ((1 : Rat) - (q11EdgeS001G002082P02LogY ^ 2))))) + ((q11EdgeS001G002082P02LogUp - q11EdgeS001G002082P02LogDown) / q11EdgeS001G002082P02LogDown)) + ((q11EdgeS001G002082P02LogK : Rat) * L2.hi))) = N3.frac (1417398642913) 1099511627776 := root129_rup_cert (1417398642913 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G002082P02LogPositive.lo = N3.frac (1417398642911) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G002082P02LogPositive.hi = N3.frac (1417398642913) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417398642911 : Int) * 1099511627776 = (1417398642911 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P02LogY) * q11EdgeS001G002082P02LogP6) / ((1 : Rat) - (q11EdgeS001G002082P02LogY ^ 2))))) + ((q11EdgeS001G002082P02LogK : Rat) * L2.lo))) = q11EdgeS001G002082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417398642913 : Int) * 1099511627776 = (1417398642913 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G002082P02LogY * q11EdgeS001G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P02LogY) * q11EdgeS001G002082P02LogP6) / ((1 : Rat) - (q11EdgeS001G002082P02LogY ^ 2))))) + ((q11EdgeS001G002082P02LogUp - q11EdgeS001G002082P02LogDown) / q11EdgeS001G002082P02LogDown)) + ((q11EdgeS001G002082P02LogK : Rat) * L2.hi))) = q11EdgeS001G002082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G002082P02LogValue : QI := ⟨((1417398642911 : Rat) / 1099511627776), ((1417398642913 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082P02LogValue_exact : logI q11EdgeS001G002082P02LogArgument = q11EdgeS001G002082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082P02LogArgument q11EdgeS001G002082P02LogK q11EdgeS001G002082P02LogPositive q11EdgeS001G002082P02LogValue q11EdgeS001G002082P02LogK_exact q11EdgeS001G002082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P02LogArgument = N3.frac (5683283665796736913378056456091616953712681) (1565824652692350529045644796730592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt7 : (0 : Int) * 1565824652692350529045644796730592025000000 < (5683283665796736913378056456091616953712681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5683283665796736913378056456091616953712680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P02LogPositive.lo = N3.frac (1417398642911) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G002082P02LogPositive.hi = N3.frac (1417398642913) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G002082P02LogValue.lo = N3.frac (1417398642911) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G002082P02LogValue.hi = N3.frac (1417398642913) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1417398642911 : Int) * 1099511627776 = (1417398642911 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G002082P02LogPositive.lo = q11EdgeS001G002082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1417398642913 : Int) * 1099511627776 = (1417398642913 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G002082P02LogPositive.hi = q11EdgeS001G002082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082P02AtanMagnitude : Rat := ((2382135783798485845709 : Rat) / 93342237725000000000)
def q11EdgeS001G002082P02AtanReduced : Rat := ((93342237725000000000 : Rat) / 2382135783798485845709)
def q11EdgeS001G002082P02AtanRatio : Rat := ((93342237725000000000 : Rat) / 2382135783798485845709)
def q11EdgeS001G002082P02AtanDown : Rat := ((43083554027 : Rat) / 1099511627776)
def q11EdgeS001G002082P02AtanUp : Rat := ((10770888507 : Rat) / 274877906944)
def q11EdgeS001G002082P02AtanIndex : Nat := 0
theorem q11EdgeS001G002082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082P02AtanArgument = q11EdgeS001G002082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082P02AtanArgument = N3.frac (2382135783798485845709) (93342237725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (0 : Int) * 93342237725000000000 ≤ (2382135783798485845709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382135783798485845709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082P02AtanMagnitude = N3.frac (2382135783798485845709) (93342237725000000000) := rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382135783798485845709 : Int) * 93342237725000000000 = (2382135783798485845709 : Int) * 93342237725000000000 := rfl
  have hBridge11 : q11EdgeS001G002082P02AtanArgument = q11EdgeS001G002082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082P02AtanMagnitude = q11EdgeS001G002082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G002082P02AtanMagnitude = N3.frac (2382135783798485845709) (93342237725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (1 : Int) * 93342237725000000000 < (2382135783798485845709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2288793546073485845708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2382135783798485845709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382135783798485845709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93342237725000000000 * (2382135783798485845709 : Int) = (93342237725000000000 : Int) * 1 * (2382135783798485845709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082P02AtanMagnitude) = N3.frac (93342237725000000000) (2382135783798485845709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082P02AtanReduced = N3.frac (93342237725000000000) (2382135783798485845709) := rfl
  have hInt14 : (2382135783798485845709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2382135783798485845709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93342237725000000000 : Int) * 2382135783798485845709 = (93342237725000000000 : Int) * 2382135783798485845709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082P02AtanMagnitude) = q11EdgeS001G002082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082P02AtanIndex_exact : atIdx q11EdgeS001G002082P02AtanReduced = q11EdgeS001G002082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G002082P02AtanReduced = N3.frac (93342237725000000000) (2382135783798485845709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2382135783798485845709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382135783798485845708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (93342237725000000000 : Int) * 8 < (1 : Int) * 2382135783798485845709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1635397881998485845708 rfl
  have hBridge13 : q11EdgeS001G002082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082P02AtanIndex]
theorem q11EdgeS001G002082P02AtanRatio_exact : (q11EdgeS001G002082P02AtanReduced - (q11EdgeS001G002082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082P02AtanReduced * ((q11EdgeS001G002082P02AtanIndex : Rat) / 4)) = q11EdgeS001G002082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G002082P02AtanReduced = N3.frac (93342237725000000000) (2382135783798485845709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2382135783798485845709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382135783798485845709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93342237725000000000 : Int) * 1 - (0 : Int) * 2382135783798485845709) * (2382135783798485845709 : Int) = (93342237725000000000 : Int) * 2382135783798485845709 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082P02AtanReduced - ((q11EdgeS001G002082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (93342237725000000000) (2382135783798485845709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2382135783798485845709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93342237725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2382135783798485845709 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082P02AtanReduced * ((q11EdgeS001G002082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082P02AtanReduced * ((q11EdgeS001G002082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2382135783798485845709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2382135783798485845709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (93342237725000000000 : Int) * 1 * (2382135783798485845709 : Int) = (93342237725000000000 : Int) * 2382135783798485845709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P02AtanReduced - ((q11EdgeS001G002082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P02AtanReduced * ((q11EdgeS001G002082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (93342237725000000000) (2382135783798485845709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082P02AtanRatio = N3.frac (93342237725000000000) (2382135783798485845709) := rfl
  have hInt35 : (2382135783798485845709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2382135783798485845709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (93342237725000000000 : Int) * 2382135783798485845709 = (93342237725000000000 : Int) * 2382135783798485845709 := rfl
  have hBridge38 : ((q11EdgeS001G002082P02AtanReduced - ((q11EdgeS001G002082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P02AtanReduced * ((q11EdgeS001G002082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082P02AtanDown_exact : rdn q11EdgeS001G002082P02AtanRatio = q11EdgeS001G002082P02AtanDown := by
  have hBridge1 : q11EdgeS001G002082P02AtanRatio = N3.frac (93342237725000000000) (2382135783798485845709) := rfl
  have hInt2 : 0 < (2382135783798485845709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43083554027 : Int) * 2382135783798485845709 ≤ (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337048835201512379857 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 < ((43083554027 : Int)+1) * 2382135783798485845709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2045086948596973465851 rfl
  have hBridge5 : (rdn q11EdgeS001G002082P02AtanRatio) = N3.frac (43083554027) 1099511627776 := root129_rdn_cert (43083554027 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43083554027 : Int) * 1099511627776 = (43083554027 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082P02AtanRatio) = q11EdgeS001G002082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082P02AtanUp_exact : rup q11EdgeS001G002082P02AtanRatio = q11EdgeS001G002082P02AtanUp := by
  have hBridge1 : q11EdgeS001G002082P02AtanRatio = N3.frac (93342237725000000000) (2382135783798485845709) := rfl
  have hInt2 : 0 < (2382135783798485845709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43083554028 : Int)-1) * 2382135783798485845709 < (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337048835201512379856 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 ≤ (43083554028 : Int) * 2382135783798485845709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2045086948596973465852 rfl
  have hBridge5 : (rup q11EdgeS001G002082P02AtanRatio) = N3.frac (43083554028) 1099511627776 := root129_rup_cert (43083554028 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P02AtanUp = N3.frac (10770888507) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43083554028 : Int) * 274877906944 = (10770888507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082P02AtanRatio) = q11EdgeS001G002082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082P02AtanH0 : Rat := ((8942920693732442494478119159347895157629135054384445837527168664923937286515809357112185149444573098272052499197438020065853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G002082P02AtanH1 : Rat := ((2464794747416713819608886179923860748773207242049541438005384502526314583899305683523193409973434203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G002082P02AtanH2 : Rat := ((1223083767375949807732654113920556991120400280837950980641919614490137038413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G002082P02AtanH3 : Rat := ((144516091221263420308841302317415088291829188089999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G002082P02AtanH4 : Rat := ((13281478282112544070517375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G002082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P02AtanP1 : Rat := ((1856192627597427916729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G002082P02AtanP2 : Rat := ((3445451070747043717749599629853152958059441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G002082P02AtanP3 : Rat := ((6395420876268326586321584587165982000390173299867142747180288489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G002082P02AtanP4 : Rat := ((11871133080911950053872346389727443081495678939096263746575483036940352293956489232481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G002082P02AtanP5 : Rat := ((22035109706016702431932043883968003610352370025407554447640529832236369805530724793349882696718843990074649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G002082P02AtanP6 : Rat := ((40901408184608730279565755393249320709543460312163272317698389073803216601410305463406010668456844759037088142240382505265903121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G002082P02AtanH6_exact : hsum (-q11EdgeS001G002082P02AtanDown ^ 2) 6 0 = q11EdgeS001G002082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge8 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (-1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082P02AtanH5_exact : hsum (-q11EdgeS001G002082P02AtanDown ^ 2) 5 1 = q11EdgeS001G002082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge8 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (-1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1856192627597427916729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH6)) = q11EdgeS001G002082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P02AtanDown ^ 2) 5 0 q11EdgeS001G002082P02AtanH6 q11EdgeS001G002082P02AtanH5 q11EdgeS001G002082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_048887ba52bd0afc : q11EdgeS001G002082P02AtanH4 = N3.frac (13281478282112544070517375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanH4_exact : hsum (-q11EdgeS001G002082P02AtanDown ^ 2) 4 2 = q11EdgeS001G002082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge8 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (-1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P02AtanH4 = N3.frac (13281478282112544070517375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_048887ba52bd0afc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1856192627597427916729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1856192627597427916729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH5) = N3.frac (-1856192627597427916729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1856192627597427916729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281478282112544070517375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH5)) = N3.frac (13281478282112544070517375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281478282112544070517375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281478282112544070517375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH5)) = q11EdgeS001G002082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P02AtanDown ^ 2) 4 1 q11EdgeS001G002082P02AtanH5 q11EdgeS001G002082P02AtanH4 q11EdgeS001G002082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_711510a10202324e : q11EdgeS001G002082P02AtanH3 = N3.frac (144516091221263420308841302317415088291829188089999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanH3_exact : hsum (-q11EdgeS001G002082P02AtanDown ^ 2) 3 3 = q11EdgeS001G002082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge8 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (-1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P02AtanH3 = N3.frac (144516091221263420308841302317415088291829188089999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_711510a10202324e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P02AtanH4 = N3.frac (13281478282112544070517375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_048887ba52bd0afc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1856192627597427916729 : Int) * (13281478282112544070517375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24652982070852656189070874499561522015447666375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH4) = N3.frac (-24652982070852656189070874499561522015447666375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24652982070852656189070874499561522015447666375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144516091221263420308841302317415088291829188089999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH4)) = N3.frac (144516091221263420308841302317415088291829188089999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144516091221263420308841302317415088291829188089999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144516091221263420308841302317415088291829188089999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH4)) = q11EdgeS001G002082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P02AtanDown ^ 2) 3 2 q11EdgeS001G002082P02AtanH4 q11EdgeS001G002082P02AtanH3 q11EdgeS001G002082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d008567d5b2a71b1 : q11EdgeS001G002082P02AtanH2 = N3.frac (1223083767375949807732654113920556991120400280837950980641919614490137038413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanH2_exact : hsum (-q11EdgeS001G002082P02AtanDown ^ 2) 2 4 = q11EdgeS001G002082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge8 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (-1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P02AtanH2 = N3.frac (1223083767375949807732654113920556991120400280837950980641919614490137038413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d008567d5b2a71b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P02AtanH3 = N3.frac (144516091221263420308841302317415088291829188089999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_711510a10202324e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1856192627597427916729 : Int) * (144516091221263420308841302317415088291829188089999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-268249703094106533714210818857108069609211939370591467270696601129693271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH3) = N3.frac (-268249703094106533714210818857108069609211939370591467270696601129693271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-268249703094106533714210818857108069609211939370591467270696601129693271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223083767375949807732654113920556991120400280837950980641919614490137038413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH3)) = N3.frac (1223083767375949807732654113920556991120400280837950980641919614490137038413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223083767375949807732654113920556991120400280837950980641919614490137038413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223083767375949807732654113920556991120400280837950980641919614490137038413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH3)) = q11EdgeS001G002082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P02AtanDown ^ 2) 2 3 q11EdgeS001G002082P02AtanH3 q11EdgeS001G002082P02AtanH2 q11EdgeS001G002082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_56e8c7e993b9c58e : q11EdgeS001G002082P02AtanH1 = N3.frac (2464794747416713819608886179923860748773207242049541438005384502526314583899305683523193409973434203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanH1_exact : hsum (-q11EdgeS001G002082P02AtanDown ^ 2) 1 5 = q11EdgeS001G002082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge8 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (-1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P02AtanH1 = N3.frac (2464794747416713819608886179923860748773207242049541438005384502526314583899305683523193409973434203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_56e8c7e993b9c58e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P02AtanH2 = N3.frac (1223083767375949807732654113920556991120400280837950980641919614490137038413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d008567d5b2a71b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1856192627597427916729 : Int) * (1223083767375949807732654113920556991120400280837950980641919614490137038413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2270279071937325557363890701971943592916481272392511283448554508349199377334151753327800438311077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH2) = N3.frac (-2270279071937325557363890701971943592916481272392511283448554508349199377334151753327800438311077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2270279071937325557363890701971943592916481272392511283448554508349199377334151753327800438311077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464794747416713819608886179923860748773207242049541438005384502526314583899305683523193409973434203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH2)) = N3.frac (2464794747416713819608886179923860748773207242049541438005384502526314583899305683523193409973434203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464794747416713819608886179923860748773207242049541438005384502526314583899305683523193409973434203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464794747416713819608886179923860748773207242049541438005384502526314583899305683523193409973434203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH2)) = q11EdgeS001G002082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P02AtanDown ^ 2) 1 4 q11EdgeS001G002082P02AtanH2 q11EdgeS001G002082P02AtanH1 q11EdgeS001G002082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1da95be398fc9322 : q11EdgeS001G002082P02AtanH0 = N3.frac (8942920693732442494478119159347895157629135054384445837527168664923937286515809357112185149444573098272052499197438020065853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanH0_exact : hsum (-q11EdgeS001G002082P02AtanDown ^ 2) 0 6 = q11EdgeS001G002082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge8 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (-1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P02AtanH0 = N3.frac (8942920693732442494478119159347895157629135054384445837527168664923937286515809357112185149444573098272052499197438020065853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1da95be398fc9322
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P02AtanH1 = N3.frac (2464794747416713819608886179923860748773207242049541438005384502526314583899305683523193409973434203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_56e8c7e993b9c58e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1856192627597427916729 : Int) * (2464794747416713819608886179923860748773207242049541438005384502526314583899305683523193409973434203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4575133838695768679640771642540986923295517768813634431066005489406723772545382279535999671104487653351991688132044481987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH1) = N3.frac (-4575133838695768679640771642540986923295517768813634431066005489406723772545382279535999671104487653351991688132044481987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4575133838695768679640771642540986923295517768813634431066005489406723772545382279535999671104487653351991688132044481987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942920693732442494478119159347895157629135054384445837527168664923937286515809357112185149444573098272052499197438020065853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH1)) = N3.frac (8942920693732442494478119159347895157629135054384445837527168664923937286515809357112185149444573098272052499197438020065853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942920693732442494478119159347895157629135054384445837527168664923937286515809357112185149444573098272052499197438020065853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942920693732442494478119159347895157629135054384445837527168664923937286515809357112185149444573098272052499197438020065853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P02AtanDown ^ 2)) * q11EdgeS001G002082P02AtanH1)) = q11EdgeS001G002082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P02AtanDown ^ 2) 0 5 q11EdgeS001G002082P02AtanH1 q11EdgeS001G002082P02AtanH0 q11EdgeS001G002082P02AtanH1_exact hBridge33
theorem q11EdgeS001G002082P02AtanP0_exact : (q11EdgeS001G002082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G002082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fcf1650e4d61daa0 : q11EdgeS001G002082P02AtanP1 = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanP1_exact : (q11EdgeS001G002082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G002082P02AtanP1 = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fcf1650e4d61daa0
  have hBridge2 : q11EdgeS001G002082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge10 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1856192627597427916729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P02AtanP0 * (q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1856192627597427916729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1856192627597427916729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P02AtanP0 * (q11EdgeS001G002082P02AtanDown ^ 2)) = q11EdgeS001G002082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P02AtanDown ^ 2) 0 q11EdgeS001G002082P02AtanP0 q11EdgeS001G002082P02AtanP1 q11EdgeS001G002082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_72c683f4b292c898 : q11EdgeS001G002082P02AtanP2 = N3.frac (3445451070747043717749599629853152958059441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanP2_exact : (q11EdgeS001G002082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G002082P02AtanP2 = N3.frac (3445451070747043717749599629853152958059441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72c683f4b292c898
  have hBridge2 : q11EdgeS001G002082P02AtanP1 = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fcf1650e4d61daa0
  have hBridge3 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge10 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1856192627597427916729 : Int) * (1856192627597427916729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3445451070747043717749599629853152958059441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P02AtanP1 * (q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (3445451070747043717749599629853152958059441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3445451070747043717749599629853152958059441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3445451070747043717749599629853152958059441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P02AtanP1 * (q11EdgeS001G002082P02AtanDown ^ 2)) = q11EdgeS001G002082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P02AtanDown ^ 2) 1 q11EdgeS001G002082P02AtanP1 q11EdgeS001G002082P02AtanP2 q11EdgeS001G002082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d19d861a528fc9fd : q11EdgeS001G002082P02AtanP3 = N3.frac (6395420876268326586321584587165982000390173299867142747180288489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanP3_exact : (q11EdgeS001G002082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G002082P02AtanP3 = N3.frac (6395420876268326586321584587165982000390173299867142747180288489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d19d861a528fc9fd
  have hBridge2 : q11EdgeS001G002082P02AtanP2 = N3.frac (3445451070747043717749599629853152958059441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72c683f4b292c898
  have hBridge3 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge10 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3445451070747043717749599629853152958059441 : Int) * (1856192627597427916729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6395420876268326586321584587165982000390173299867142747180288489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P02AtanP2 * (q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (6395420876268326586321584587165982000390173299867142747180288489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6395420876268326586321584587165982000390173299867142747180288489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6395420876268326586321584587165982000390173299867142747180288489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P02AtanP2 * (q11EdgeS001G002082P02AtanDown ^ 2)) = q11EdgeS001G002082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P02AtanDown ^ 2) 2 q11EdgeS001G002082P02AtanP2 q11EdgeS001G002082P02AtanP3 q11EdgeS001G002082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_662bba12f92b0fac : q11EdgeS001G002082P02AtanP4 = N3.frac (11871133080911950053872346389727443081495678939096263746575483036940352293956489232481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanP4_exact : (q11EdgeS001G002082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G002082P02AtanP4 = N3.frac (11871133080911950053872346389727443081495678939096263746575483036940352293956489232481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_662bba12f92b0fac
  have hBridge2 : q11EdgeS001G002082P02AtanP3 = N3.frac (6395420876268326586321584587165982000390173299867142747180288489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d19d861a528fc9fd
  have hBridge3 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge10 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6395420876268326586321584587165982000390173299867142747180288489 : Int) * (1856192627597427916729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11871133080911950053872346389727443081495678939096263746575483036940352293956489232481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P02AtanP3 * (q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (11871133080911950053872346389727443081495678939096263746575483036940352293956489232481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11871133080911950053872346389727443081495678939096263746575483036940352293956489232481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11871133080911950053872346389727443081495678939096263746575483036940352293956489232481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P02AtanP3 * (q11EdgeS001G002082P02AtanDown ^ 2)) = q11EdgeS001G002082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P02AtanDown ^ 2) 3 q11EdgeS001G002082P02AtanP3 q11EdgeS001G002082P02AtanP4 q11EdgeS001G002082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cff1ac54fb665d8f : q11EdgeS001G002082P02AtanP5 = N3.frac (22035109706016702431932043883968003610352370025407554447640529832236369805530724793349882696718843990074649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanP5_exact : (q11EdgeS001G002082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G002082P02AtanP5 = N3.frac (22035109706016702431932043883968003610352370025407554447640529832236369805530724793349882696718843990074649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cff1ac54fb665d8f
  have hBridge2 : q11EdgeS001G002082P02AtanP4 = N3.frac (11871133080911950053872346389727443081495678939096263746575483036940352293956489232481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_662bba12f92b0fac
  have hBridge3 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge10 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11871133080911950053872346389727443081495678939096263746575483036940352293956489232481 : Int) * (1856192627597427916729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22035109706016702431932043883968003610352370025407554447640529832236369805530724793349882696718843990074649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P02AtanP4 * (q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (22035109706016702431932043883968003610352370025407554447640529832236369805530724793349882696718843990074649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22035109706016702431932043883968003610352370025407554447640529832236369805530724793349882696718843990074649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22035109706016702431932043883968003610352370025407554447640529832236369805530724793349882696718843990074649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P02AtanP4 * (q11EdgeS001G002082P02AtanDown ^ 2)) = q11EdgeS001G002082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P02AtanDown ^ 2) 4 q11EdgeS001G002082P02AtanP4 q11EdgeS001G002082P02AtanP5 q11EdgeS001G002082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6e19d19b530b8fbe : q11EdgeS001G002082P02AtanP6 = N3.frac (40901408184608730279565755393249320709543460312163272317698389073803216601410305463406010668456844759037088142240382505265903121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanP6_exact : (q11EdgeS001G002082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G002082P02AtanP6 = N3.frac (40901408184608730279565755393249320709543460312163272317698389073803216601410305463406010668456844759037088142240382505265903121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6e19d19b530b8fbe
  have hBridge2 : q11EdgeS001G002082P02AtanP5 = N3.frac (22035109706016702431932043883968003610352370025407554447640529832236369805530724793349882696718843990074649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cff1ac54fb665d8f
  have hBridge3 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43083554027 : Int) * (43083554027 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1856192627597427916729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P02AtanDown ^ 2) = (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanDown) := pow_two q11EdgeS001G002082P02AtanDown
  have hBridge10 : (q11EdgeS001G002082P02AtanDown ^ 2) = N3.frac (1856192627597427916729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22035109706016702431932043883968003610352370025407554447640529832236369805530724793349882696718843990074649 : Int) * (1856192627597427916729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (40901408184608730279565755393249320709543460312163272317698389073803216601410305463406010668456844759037088142240382505265903121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P02AtanP5 * (q11EdgeS001G002082P02AtanDown ^ 2)) = N3.frac (40901408184608730279565755393249320709543460312163272317698389073803216601410305463406010668456844759037088142240382505265903121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40901408184608730279565755393249320709543460312163272317698389073803216601410305463406010668456844759037088142240382505265903121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (40901408184608730279565755393249320709543460312163272317698389073803216601410305463406010668456844759037088142240382505265903121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P02AtanP5 * (q11EdgeS001G002082P02AtanDown ^ 2)) = q11EdgeS001G002082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P02AtanDown ^ 2) 5 q11EdgeS001G002082P02AtanP5 q11EdgeS001G002082P02AtanP6 q11EdgeS001G002082P02AtanP5_exact hBridge19
def q11EdgeS001G002082P02AtanSeries : QI := ⟨((6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773 : Rat) / (45045 * 2 ^ 520)), ((6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G002082P02AtanShifted : QI := ⟨((6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773 : Rat) / (45045 * 2 ^ 520)), ((6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G002082P02AtanPositive : QI := ⟨((4516779381411340824905239024634916028912830761710870355787220591199918712977642078498857143840407624830870797468385801322782333688099645348345871155676788385772427214251468057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4516779381414022922844423969543567303866164402639271854854904971559429171708422417170741589368332547277785925005672646082335346415123960895592597078243798504630259031133280999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G002082P02AtanValue : QI := ⟨((421011825529 : Rat) / 274877906944), ((842023651059 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_68d4e17e47769b12 : q11EdgeS001G002082P02AtanSeries.lo = N3.frac (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_faa808e201b0f754 : q11EdgeS001G002082P02AtanSeries.hi = N3.frac (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanSeries_exact : atser q11EdgeS001G002082P02AtanRatio = q11EdgeS001G002082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082P02AtanRatio q11EdgeS001G002082P02AtanDown q11EdgeS001G002082P02AtanUp q11EdgeS001G002082P02AtanH0 q11EdgeS001G002082P02AtanP6 q11EdgeS001G002082P02AtanSeries
    q11EdgeS001G002082P02AtanDown_exact q11EdgeS001G002082P02AtanUp_exact q11EdgeS001G002082P02AtanH0_exact q11EdgeS001G002082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P02AtanDown = N3.frac (43083554027) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082P02AtanUp = N3.frac (10770888507) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G002082P02AtanH0 = N3.frac (8942920693732442494478119159347895157629135054384445837527168664923937286515809357112185149444573098272052499197438020065853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1da95be398fc9322
  have hBridge7 : q11EdgeS001G002082P02AtanP6 = N3.frac (40901408184608730279565755393249320709543460312163272317698389073803216601410305463406010668456844759037088142240382505265903121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6e19d19b530b8fbe
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43083554027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43083554027 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (43083554027 : Int) * (8942920693732442494478119159347895157629135054384445837527168664923937286515809357112185149444573098272052499197438020065853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (385292806867598006493518695971108863112446521344851855469557035255591911929163651026774965586122334121354754193353195077491087823340031 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanH0) = N3.frac (385292806867598006493518695971108863112446521344851855469557035255591911929163651026774965586122334121354754193353195077491087823340031) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43083554027 : Int) * (40901408184608730279565755393249320709543460312163272317698389073803216601410305463406010668456844759037088142240382505265903121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1762178029301970220855542036584123739870665646863616628144672053952067372813244219827226132070998855893926183472974580486769149114551418267 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanP6) = N3.frac (1762178029301970220855542036584123739870665646863616628144672053952067372813244219827226132070998855893926183472974580486769149114551418267) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1762178029301970220855542036584123739870665646863616628144672053952067372813244219827226132070998855893926183472974580486769149114551418267 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1762178029301970220855542036584123739870665646863616628144672053952067372813244219827226132070998855893926183472974580486769149114551418267 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanP6) / (13 : Rat)) = N3.frac (1762178029301970220855542036584123739870665646863616628144672053952067372813244219827226132070998855893926183472974580486769149114551418267) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((385292806867598006493518695971108863112446521344851855469557035255591911929163651026774965586122334121354754193353195077491087823340031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1762178029301970220855542036584123739870665646863616628144672053952067372813244219827226132070998855893926183472974580486769149114551418267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanH0) - ((q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanP6) / (13 : Rat))) = N3.frac (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((385292806867598006493518695971108863112446521344851855469557035255591911929163651026774965586122334121354754193353195077491087823340031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1762178029301970220855542036584123739870665646863616628144672053952067372813244219827226132070998855893926183472974580486769149114551418267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6055275490342415284192575874484210979851314807185512910804017852337913106455251325681198136815288325579682532823848158738750920504076276632162897604112392804083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanH0) + ((q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanP6) / (13 : Rat))) = N3.frac (6055275490342415284192575874484210979851314807185512910804017852337913106455251325681198136815288325579682532823848158738750920504076276632162897604112392804083) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10770888507 : Int) * 1099511627776 - (43083554027 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G002082P02AtanUp - q11EdgeS001G002082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6055275490342415284192575874484210979851314807185512910804017852337913106455251325681198136815288325579682532823848158738750920504076276632162897604112392804083 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanH0) + ((q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P02AtanUp - q11EdgeS001G002082P02AtanDown)) = N3.frac (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082P02AtanSeries.lo = N3.frac (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68d4e17e47769b12
  have hBridge52 : q11EdgeS001G002082P02AtanSeries.hi = N3.frac (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_faa808e201b0f754
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanH0) - ((q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanP6) / (13 : Rat))) = q11EdgeS001G002082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanH0) + ((q11EdgeS001G002082P02AtanDown * q11EdgeS001G002082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P02AtanUp - q11EdgeS001G002082P02AtanDown)) = q11EdgeS001G002082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bb1b43938a14fcc2 : q11EdgeS001G002082P02AtanShifted.lo = N3.frac (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f39a1e1b5a0a965 : q11EdgeS001G002082P02AtanShifted.hi = N3.frac (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanShifted_exact : atanS q11EdgeS001G002082P02AtanReduced = q11EdgeS001G002082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082P02AtanReduced q11EdgeS001G002082P02AtanRatio q11EdgeS001G002082P02AtanIndex q11EdgeS001G002082P02AtanSeries q11EdgeS001G002082P02AtanShifted
    q11EdgeS001G002082P02AtanIndex_exact q11EdgeS001G002082P02AtanRatio_exact q11EdgeS001G002082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P02AtanSeries.lo = N3.frac (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68d4e17e47769b12
  have hBridge5 : q11EdgeS001G002082P02AtanSeries.hi = N3.frac (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_faa808e201b0f754
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082P02AtanSeries.lo) = N3.frac (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082P02AtanSeries.hi) = N3.frac (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082P02AtanShifted.lo = N3.frac (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb1b43938a14fcc2
  have hBridge17 : q11EdgeS001G002082P02AtanShifted.hi = N3.frac (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f39a1e1b5a0a965
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082P02AtanSeries.lo) = q11EdgeS001G002082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082P02AtanSeries.hi) = q11EdgeS001G002082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f0c956d79515ca45 : q11EdgeS001G002082P02AtanPositive.lo = N3.frac (4516779381411340824905239024634916028912830761710870355787220591199918712977642078498857143840407624830870797468385801322782333688099645348345871155676788385772427214251468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed1cad0760727769 : q11EdgeS001G002082P02AtanPositive.hi = N3.frac (4516779381414022922844423969543567303866164402639271854854904971559429171708422417170741589368332547277785925005672646082335346415123960895592597078243798504630259031133280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P02AtanPositive_exact : atanP q11EdgeS001G002082P02AtanMagnitude = q11EdgeS001G002082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082P02AtanMagnitude q11EdgeS001G002082P02AtanReduced q11EdgeS001G002082P02AtanShifted q11EdgeS001G002082P02AtanPositive
    q11EdgeS001G002082P02AtanReduced_exact q11EdgeS001G002082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P02AtanMagnitude = N3.frac (2382135783798485845709) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (1 : Int) * 93342237725000000000 < (2382135783798485845709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2288793546073485845708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082P02AtanShifted.lo = N3.frac (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb1b43938a14fcc2
  have hBridge24 : q11EdgeS001G002082P02AtanShifted.hi = N3.frac (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f39a1e1b5a0a965
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6055275490483034447641559744546795027067347983427958514140361477828363831701576195656334479173607513992177528664742562851114681832401730696636438415734233782003 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4516779381411340824905239024634916028912830761710870355787220591199918712977642078498857143840407624830870797468385801322782333688099645348345871155676788385772427214251468057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P02AtanShifted.hi) = N3.frac (4516779381411340824905239024634916028912830761710870355787220591199918712977642078498857143840407624830870797468385801322782333688099645348345871155676788385772427214251468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6055275490342415271980682131421557349322408493657535393500304919573049873412673991793371243219505882177005437571826087393842469036362433858852694240271064213773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4516779381414022922844423969543567303866164402639271854854904971559429171708422417170741589368332547277785925005672646082335346415123960895592597078243798504630259031133280999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P02AtanShifted.lo) = N3.frac (4516779381414022922844423969543567303866164402639271854854904971559429171708422417170741589368332547277785925005672646082335346415123960895592597078243798504630259031133280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082P02AtanPositive.lo = N3.frac (4516779381411340824905239024634916028912830761710870355787220591199918712977642078498857143840407624830870797468385801322782333688099645348345871155676788385772427214251468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0c956d79515ca45
  have hBridge46 : q11EdgeS001G002082P02AtanPositive.hi = N3.frac (4516779381414022922844423969543567303866164402639271854854904971559429171708422417170741589368332547277785925005672646082335346415123960895592597078243798504630259031133280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed1cad0760727769
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4516779381411340824905239024634916028912830761710870355787220591199918712977642078498857143840407624830870797468385801322782333688099645348345871155676788385772427214251468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4516779381411340824905239024634916028912830761710870355787220591199918712977642078498857143840407624830870797468385801322782333688099645348345871155676788385772427214251468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P02AtanShifted.hi) = q11EdgeS001G002082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4516779381414022922844423969543567303866164402639271854854904971559429171708422417170741589368332547277785925005672646082335346415123960895592597078243798504630259031133280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4516779381414022922844423969543567303866164402639271854854904971559429171708422417170741589368332547277785925005672646082335346415123960895592597078243798504630259031133280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P02AtanShifted.lo) = q11EdgeS001G002082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082P02AtanValue_exact : atanI q11EdgeS001G002082P02AtanArgument = q11EdgeS001G002082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082P02AtanArgument q11EdgeS001G002082P02AtanMagnitude q11EdgeS001G002082P02AtanPositive q11EdgeS001G002082P02AtanValue
    q11EdgeS001G002082P02AtanMagnitude_exact q11EdgeS001G002082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P02AtanArgument = N3.frac (2382135783798485845709) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (0 : Int) * 93342237725000000000 ≤ (2382135783798485845709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382135783798485845709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P02AtanPositive.lo = N3.frac (4516779381411340824905239024634916028912830761710870355787220591199918712977642078498857143840407624830870797468385801322782333688099645348345871155676788385772427214251468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0c956d79515ca45
  have hBridge10 : q11EdgeS001G002082P02AtanPositive.hi = N3.frac (4516779381414022922844423969543567303866164402639271854854904971559429171708422417170741589368332547277785925005672646082335346415123960895592597078243798504630259031133280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed1cad0760727769
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1684047302116 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4516779381411340824905239024634916028912830761710870355787220591199918712977642078498857143840407624830870797468385801322782333688099645348345871155676788385772427214251468057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1442460158843808333022980756454125131666736711240510550695349180366358470392685967925871179703712983398115250154284141600530714838145063649722030175350831040112748749737951232 rfl
  have hInt13 : (4516779381411340824905239024634916028912830761710870355787220591199918712977642078498857143840407624830870797468385801322782333688099645348345871155676788385772427214251468057 : Int) * 1099511627776 < ((1684047302116 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1506537439809825877671901841417858944565236108039686518150148013151448466788285338568466846472694071779118563576234726371673111584043086952021640329918007359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G002082P02AtanPositive.lo) = N3.frac (1684047302116) 1099511627776 := root129_rdn_cert (1684047302116 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1684047302118 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4516779381414022922844423969543567303866164402639271854854904971559429171708422417170741589368332547277785925005672646082335346415123960895592597078243798504630259031133280999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1442460431158067953552145107259751030242192001548512929945120548425312661031943329215468296653518756461782252630913623283676820501468767256166987892919887545878453218101428223 rfl
  have hInt17 : (4516779381414022922844423969543567303866164402639271854854904971559429171708422417170741589368332547277785925005672646082335346415123960895592597078243798504630259031133280999 : Int) * 1099511627776 ≤ (1684047302118 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1506537167495566257142737490612233045989780817731684138900376645092494276149027977278869729522888298715451561099605244688527005920719383345576682612348950854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G002082P02AtanPositive.hi) = N3.frac (1684047302118) 1099511627776 := root129_rup_cert (1684047302118 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082P02AtanValue.lo = N3.frac (421011825529) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G002082P02AtanValue.hi = N3.frac (842023651059) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684047302116 : Int) * 274877906944 = (421011825529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082P02AtanPositive.lo) = q11EdgeS001G002082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684047302118 : Int) * 549755813888 = (842023651059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082P02AtanPositive.hi) = q11EdgeS001G002082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082P02 : EV := ⟨⟨((-618362669239 : Rat) / 1099511627776), ((-154590667309 : Rat) / 274877906944)⟩, ⟨((1417398642911 : Rat) / 2199023255552), ((1417398642913 : Rat) / 2199023255552)⟩, ⟨((421011825529 : Rat) / 274877906944), ((842023651059 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G002082P02AtU_exact : edge q11EdgeS001G002082P02U q11EdgeS001G002082Y = q11EdgeS001G002082P02 := by
  refine q11Edge082_exact q11EdgeS001G002082P02U q11EdgeS001G002082Y q11EdgeS001G002082P02LogArgument q11EdgeS001G002082P02AtanArgument q11EdgeS001G002082P02LogValue q11EdgeS001G002082P02AtanValue q11EdgeS001G002082P02
    q11EdgeS001G002082P02LogArgument_exact q11EdgeS001G002082P02AtanArgument_exact q11EdgeS001G002082P02LogValue_exact q11EdgeS001G002082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P02U = N3.frac (2382135783798485845709) (1251329154416355205000) := rfl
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
  have hInt18 : (0 : Int) * 1251329154416355205000 ≤ (2382135783798485845709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382135783798485845709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082P02LogValue.lo = N3.frac (1417398642911) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G002082P02LogValue.hi = N3.frac (1417398642913) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1417398642911 : Int) * (2199023255552 : Int) = (1417398642911 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.lo) = N3.frac (1417398642911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1417398642913 : Int) * (2199023255552 : Int) = (1417398642913 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.hi) = N3.frac (1417398642913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082P02AtanValue.lo = N3.frac (421011825529) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G002082P02AtanValue.hi = N3.frac (842023651059) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1417398642911 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781624612641 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.lo) - (1 : Rat)) = N3.frac (-781624612641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2382135783798485845709 : Int) * (-781624612641 : Int) * (2751701910911784741373120348160000 : Int) = (-1861935959269756422754618417007469 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1861935959269756422754618417007469) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074883558949915914598875136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (421011825529 : Int) * (1074883558949915914598875136 : Int) = (122806830948637943379765625 : Int) * 250265830883271041 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082P02AtanValue.lo) = N3.frac (122806830948637943379765625) (1074883558949915914598875136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074883558949915914598875136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1861935959269756422754618417007469 : Int) * 1074883558949915914598875136 + (122806830948637943379765625 : Int) * 2751701910911784741373120348160000) * (2751701910911784741373120348160000 : Int) = (-1547550472041243287702418417007469 : Int) * 2751701910911784741373120348160000 * 1074883558949915914598875136 := rfl
  have hBridge57 : ((q11EdgeS001G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P02AtanValue.lo)) = N3.frac (-1547550472041243287702418417007469) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1417398642913 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781624612639 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.hi) - (1 : Rat)) = N3.frac (-781624612639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2382135783798485845709 : Int) * (-781624612639 : Int) * (2751701910911784741373120348160000 : Int) = (-1861935959264992151187021445316051 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1861935959264992151187021445316051) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149767117899831829197750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (842023651059 : Int) * (2149767117899831829197750272 : Int) = (245613661897567581252421875 : Int) * 250265830883271041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082P02AtanValue.hi) = N3.frac (245613661897567581252421875) (2149767117899831829197750272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149767117899831829197750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1861935959264992151187021445316051 : Int) * 2149767117899831829197750272 + (245613661897567581252421875 : Int) * 2751701910911784741373120348160000) * (2751701910911784741373120348160000 : Int) = (-1547550472036105647183921445316051 : Int) * 2751701910911784741373120348160000 * 2149767117899831829197750272 := rfl
  have hBridge77 : ((q11EdgeS001G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P02AtanValue.hi)) = N3.frac (-1547550472036105647183921445316051) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751701910911784741373120348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-618362669239 : Int) * 2751701910911784741373120348160000 ≤ (-1547550472041243287702418417007469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1883608268354019758879199310381056 rfl
  have hInt80 : (-1547550472041243287702418417007469 : Int) * 1099511627776 < ((-618362669239 : Int)+1) * 2751701910911784741373120348160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868093642557764982493921037778943 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P02AtanValue.lo))) = N3.frac (-618362669239) 1099511627776 := root129_rdn_cert (-618362669239 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751701910911784741373120348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-618362669236 : Int)-1) * 2751701910911784741373120348160000 < (-1547550472036105647183921445316051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2029099935950988257490555763687423 rfl
  have hInt84 : (-1547550472036105647183921445316051 : Int) * 1099511627776 ≤ (-618362669236 : Int) * 2751701910911784741373120348160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 722601974960796483882564584472576 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P02AtanValue.hi))) = N3.frac (-618362669236) 1099511627776 := root129_rup_cert (-618362669236 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082P02.g.lo = N3.frac (-618362669239) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-618362669239 : Int) * 1099511627776 = (-618362669239 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P02AtanValue.lo))) = q11EdgeS001G002082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082P02.g.hi = N3.frac (-154590667309) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-618362669236 : Int) * 274877906944 = (-154590667309 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P02AtanValue.hi))) = q11EdgeS001G002082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082P02.l.lo = N3.frac (1417398642911) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1417398642911 : Int) * 2199023255552 = (1417398642911 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.lo) = q11EdgeS001G002082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082P02.l.hi = N3.frac (1417398642913) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1417398642913 : Int) * 2199023255552 = (1417398642913 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P02LogValue.hi) = q11EdgeS001G002082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082P02.a.lo = N3.frac (421011825529) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421011825529 : Int) * 274877906944 = (421011825529 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G002082P02AtanValue.lo = q11EdgeS001G002082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082P02.a.hi = N3.frac (842023651059) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (842023651059 : Int) * 549755813888 = (842023651059 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G002082P02AtanValue.hi = q11EdgeS001G002082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082P02_exact : edge (q11EdgeS001G002082X - pinnedEdge 2) q11EdgeS001G002082Y = q11EdgeS001G002082P02 := by
  rw [q11EdgeS001G002082P02U_exact]
  exact q11EdgeS001G002082P02AtU_exact

end Li2Lean.P0.Q11Data
end
