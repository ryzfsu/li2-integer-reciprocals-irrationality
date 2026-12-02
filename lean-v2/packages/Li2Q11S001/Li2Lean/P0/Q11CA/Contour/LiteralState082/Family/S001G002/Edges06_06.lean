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
def q11EdgeS001G002082P06U : Rat := ((1756471206590308243209 : Rat) / 1251329154416355205000)
def q11EdgeS001G002082P06LogArgument : Rat := ((3093903872924323713246195902108495894617681 : Rat) / 1565824652692350529045644796730592025000000)
def q11EdgeS001G002082P06AtanArgument : Rat := ((1756471206590308243209 : Rat) / 93342237725000000000)
theorem q11EdgeS001G002082P06U_exact : q11EdgeS001G002082X - pinnedEdge 6 = q11EdgeS001G002082P06U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 32 - (32 : Int) * 1251329154416355205000) * (1251329154416355205000 : Int) = (1756471206590308243209 : Int) * 1251329154416355205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G002082X - pinnedEdge 6) = N3.frac (1756471206590308243209) (1251329154416355205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082P06U = N3.frac (1756471206590308243209) (1251329154416355205000) := rfl
  have hInt9 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1756471206590308243209 : Int) * 1251329154416355205000 = (1756471206590308243209 : Int) * 1251329154416355205000 := rfl
  have hBridge12 : (q11EdgeS001G002082X - pinnedEdge 6) = q11EdgeS001G002082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082P06LogArgument_exact : q11EdgeS001G002082P06U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082P06LogArgument := by
  have hBridge1 : q11EdgeS001G002082P06U = N3.frac (1756471206590308243209) (1251329154416355205000) := rfl
  have hInt2 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1756471206590308243209 : Int) * (1756471206590308243209 : Int) * (1565824652692350529045644796730592025000000 : Int) = (3085191099580813300070570902108495894617681 : Int) * 1251329154416355205000 * 1251329154416355205000 := rfl
  have hBridge6 : (q11EdgeS001G002082P06U * q11EdgeS001G002082P06U) = N3.frac (3085191099580813300070570902108495894617681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06U ^ 2) = (q11EdgeS001G002082P06U * q11EdgeS001G002082P06U) := pow_two q11EdgeS001G002082P06U
  have hBridge8 : (q11EdgeS001G002082P06U ^ 2) = N3.frac (3085191099580813300070570902108495894617681) (1565824652692350529045644796730592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3085191099580813300070570902108495894617681 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 1565824652692350529045644796730592025000000) * (1565824652692350529045644796730592025000000 : Int) = (3093903872924323713246195902108495894617681 : Int) * 1565824652692350529045644796730592025000000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082P06U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (3093903872924323713246195902108495894617681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082P06LogArgument = N3.frac (3093903872924323713246195902108495894617681) (1565824652692350529045644796730592025000000) := rfl
  have hInt23 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3093903872924323713246195902108495894617681 : Int) * 1565824652692350529045644796730592025000000 = (3093903872924323713246195902108495894617681 : Int) * 1565824652692350529045644796730592025000000 := rfl
  have hBridge26 : ((q11EdgeS001G002082P06U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082P06AtanArgument_exact : q11EdgeS001G002082P06U / q11EdgeS001G002082Y = q11EdgeS001G002082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G002082P06U = N3.frac (1756471206590308243209) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1756471206590308243209 : Int) * 250265830883271041 * (93342237725000000000 : Int) = (1756471206590308243209 : Int) * 1251329154416355205000 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082P06U / q11EdgeS001G002082Y) = N3.frac (1756471206590308243209) (93342237725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082P06AtanArgument = N3.frac (1756471206590308243209) (93342237725000000000) := rfl
  have hInt10 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1756471206590308243209 : Int) * 93342237725000000000 = (1756471206590308243209 : Int) * 93342237725000000000 := rfl
  have hBridge13 : (q11EdgeS001G002082P06U / q11EdgeS001G002082Y) = q11EdgeS001G002082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082P06LogK : Int := 1
def q11EdgeS001G002082P06LogDown : Rat := ((1086259332311 : Rat) / 1099511627776)
def q11EdgeS001G002082P06LogUp : Rat := ((135782416539 : Rat) / 137438953472)
def q11EdgeS001G002082P06LogY : Rat := ((-13252295465 : Rat) / 2185770960087)
theorem q11EdgeS001G002082P06LogK_exact : logRed q11EdgeS001G002082P06LogArgument = q11EdgeS001G002082P06LogK := by
  have hBridge1 : q11EdgeS001G002082P06LogArgument = N3.frac (3093903872924323713246195902108495894617681) (1565824652692350529045644796730592025000000) := rfl
  have hInt2 : (1565824652692350529045644796730592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-284464436095251544121291105907266815907279 : Int) * 3093903872924323713246195902108495894617681 + (562071633647508791496205758298831497368034 : Int) * 1565824652692350529045644796730592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082P06LogArgument.num = (3093903872924323713246195902108495894617681 : Int) ∧ q11EdgeS001G002082P06LogArgument.den = (1565824652692350529045644796730592025000000 : Nat) := N3.canonical hInt2 (-284464436095251544121291105907266815907279) (562071633647508791496205758298831497368034) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3093903872924323713246195902108495894617681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3093903872924323713246195902108495894617681 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3093903872924323713246195902108495894617681 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565824652692350529045644796730592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565824652692350529045644796730592025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565824652692350529045644796730592025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3131649305384701058091289593461184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3093903872924323713246195902108495894617681 : Int) * 1 * (3131649305384701058091289593461184050000000 : Int) = (3093903872924323713246195902108495894617681 : Int) * 1565824652692350529045644796730592025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082P06LogArgument / pow2z (1 : Int)) = N3.frac (3093903872924323713246195902108495894617681) (3131649305384701058091289593461184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3131649305384701058091289593461184050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3131649305384701058091289593461184049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3093903872924323713246195902108495894617681 : Int) * 3 ≤ (4 : Int) * 3131649305384701058091289593461184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3244885602765833092626570667519248516146957 rfl
  have hBridge42 : (q11EdgeS001G002082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3131649305384701058091289593461184050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3131649305384701058091289593461184049999999 rfl
  have hInt45 : (2 : Int) * 3131649305384701058091289593461184050000000 ≤ (3093903872924323713246195902108495894617681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3018413008003569023556008519403119583853043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G002082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G002082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3093903872924323713246195902108495894617681 : Int) - (Nat.log2 1565824652692350529045644796730592025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G002082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G002082P06LogDown_exact : rdn (q11EdgeS001G002082P06LogArgument / pow2z q11EdgeS001G002082P06LogK) = q11EdgeS001G002082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G002082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P06LogArgument = N3.frac (3093903872924323713246195902108495894617681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3131649305384701058091289593461184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3093903872924323713246195902108495894617681 : Int) * 1 * (3131649305384701058091289593461184050000000 : Int) = (3093903872924323713246195902108495894617681 : Int) * 1565824652692350529045644796730592025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P06LogArgument / pow2z q11EdgeS001G002082P06LogK) = N3.frac (3093903872924323713246195902108495894617681) (3131649305384701058091289593461184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3131649305384701058091289593461184050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086259332311 : Int) * 3131649305384701058091289593461184050000000 ≤ (3093903872924323713246195902108495894617681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2101510858702051489004654001616953950307456 rfl
  have hInt18 : (3093903872924323713246195902108495894617681 : Int) * 1099511627776 < ((1086259332311 : Int)+1) * 3131649305384701058091289593461184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030138446682649569086635591844230099692543 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082P06LogArgument / pow2z q11EdgeS001G002082P06LogK)) = N3.frac (1086259332311) 1099511627776 := root129_rdn_cert (1086259332311 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P06LogDown = N3.frac (1086259332311) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086259332311 : Int) * 1099511627776 = (1086259332311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082P06LogArgument / pow2z q11EdgeS001G002082P06LogK)) = q11EdgeS001G002082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P06LogUp_exact : rup (q11EdgeS001G002082P06LogArgument / pow2z q11EdgeS001G002082P06LogK) = q11EdgeS001G002082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G002082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P06LogArgument = N3.frac (3093903872924323713246195902108495894617681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3131649305384701058091289593461184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3093903872924323713246195902108495894617681 : Int) * 1 * (3131649305384701058091289593461184050000000 : Int) = (3093903872924323713246195902108495894617681 : Int) * 1565824652692350529045644796730592025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P06LogArgument / pow2z q11EdgeS001G002082P06LogK) = N3.frac (3093903872924323713246195902108495894617681) (3131649305384701058091289593461184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3131649305384701058091289593461184050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086259332312 : Int)-1) * 3131649305384701058091289593461184050000000 < (3093903872924323713246195902108495894617681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2101510858702051489004654001616953950307455 rfl
  have hInt18 : (3093903872924323713246195902108495894617681 : Int) * 1099511627776 ≤ (1086259332312 : Int) * 3131649305384701058091289593461184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1030138446682649569086635591844230099692544 rfl
  have hBridge19 : (rup (q11EdgeS001G002082P06LogArgument / pow2z q11EdgeS001G002082P06LogK)) = N3.frac (1086259332312) 1099511627776 := root129_rup_cert (1086259332312 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P06LogUp = N3.frac (135782416539) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086259332312 : Int) * 137438953472 = (135782416539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082P06LogArgument / pow2z q11EdgeS001G002082P06LogK)) = q11EdgeS001G002082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P06LogY_exact : logCoordinate q11EdgeS001G002082P06LogDown = q11EdgeS001G002082P06LogY := by
  have hBridge1 : q11EdgeS001G002082P06LogDown = N3.frac (1086259332311) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086259332311 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13252295465 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082P06LogDown - (1 : Rat)) = N3.frac (-13252295465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086259332311 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185770960087 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082P06LogDown + (1 : Rat)) = N3.frac (2185770960087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13252295465 : Int) * 1099511627776 * (2185770960087 : Int) = (-13252295465 : Int) * 1099511627776 * (2185770960087 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082P06LogDown - (1 : Rat)) / (q11EdgeS001G002082P06LogDown + (1 : Rat))) = N3.frac (-13252295465) (2185770960087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082P06LogDown = ((q11EdgeS001G002082P06LogDown - (1 : Rat)) / (q11EdgeS001G002082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082P06LogDown = N3.frac (-13252295465) (2185770960087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt23 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13252295465 : Int) * 2185770960087 = (-13252295465 : Int) * 2185770960087 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082P06LogDown = q11EdgeS001G002082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082P06LogH0 : Rat := ((788744402022993835812143206094185140755554668856080469731979797281993536355918764371221333958856770649194554189743931894836 : Rat) / 788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911)
def q11EdgeS001G002082P06LogH1 : Rat := ((55031327485208995797720646024086871259416288908598028400723878253275604363655715223745439933215093 : Rat) / 165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919)
def q11EdgeS001G002082P06LogH2 : Rat := ((34556023849174270457063331511179506864249160235313891941612054117112223776 : Rat) / 172775582550021519257516980726429332174474493289132152785756868567343335755)
def q11EdgeS001G002082P06LogH3 : Rat := ((3099835803117129798718256409187996965793005730791 : Rat) / 21698230230343907098122961876047404895409714300637)
def q11EdgeS001G002082P06LogH4 : Rat := ((648828669130517631526164 : Rat) / 5839282398839567024169251)
def q11EdgeS001G002082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P06LogP1 : Rat := ((175623335091659566225 : Rat) / 4777594689959645747047569)
def q11EdgeS001G002082P06LogP2 : Rat := ((30843555828717342418577196830555160750625 : Rat) / 22825411021530603570752726129348568786080348809761)
def q11EdgeS001G002082P06LogP3 : Rat := ((5416848140725135395984295266555105475650996694712432897640625 : Rat) / 109050562492610984882017211211746305762070913946127566563477711848998521009)
def q11EdgeS001G002082P06LogP4 : Rat := ((951324936159203547454871209687435695955351053556666987973610544496534513437890625 : Rat) / 520999388301810751624563996666550530284245831598059600629765355177251837860494329371522009368877121)
def q11EdgeS001G002082P06LogP5 : Rat := ((167074858044139448935233658541986462364916136845233932448931215390085721448203081445192863166494140625 : Rat) / 2489123911022954623242832732512240533210552823718580286244875415371197976023938296451183914981539709144821382796922502768849)
def q11EdgeS001G002082P06LogP6 : Rat := ((29342243779677356242497207910208955306356804038266862833582899439330167504131756314189863598473085183828117258691650390625 : Rat) / 11892025179954853740180543579058260707418063852741236448908285621788510852361727984609056692879318205403633903348414624273076429871949473469414378081)
theorem q11EdgeS001G002082P06LogH6_exact : hsum (q11EdgeS001G002082P06LogY ^ 2) 6 0 = q11EdgeS001G002082P06LogH6 := by
  have hBridge1 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt2 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge6 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge8 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082P06LogH5_exact : hsum (q11EdgeS001G002082P06LogY ^ 2) 5 1 = q11EdgeS001G002082P06LogH5 := by
  have hBridge1 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt2 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge6 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge8 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (175623335091659566225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4777594689959645747047569 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH6)) = q11EdgeS001G002082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P06LogY ^ 2) 5 0 q11EdgeS001G002082P06LogH6 q11EdgeS001G002082P06LogH5 q11EdgeS001G002082P06LogH6_exact hBridge32
theorem q11EdgeS001G002082P06LogH4_exact : hsum (q11EdgeS001G002082P06LogY ^ 2) 4 2 = q11EdgeS001G002082P06LogH4 := by
  have hBridge1 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt2 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge6 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge8 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P06LogH4 = N3.frac (648828669130517631526164) (5839282398839567024169251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52553541589556103217523259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (175623335091659566225 : Int) * (1 : Int) * (52553541589556103217523259 : Int) = (175623335091659566225 : Int) * 4777594689959645747047569 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH5) = N3.frac (175623335091659566225) (52553541589556103217523259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52553541589556103217523259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5839282398839567024169251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52553541589556103217523259 + (175623335091659566225 : Int) * 9) * (5839282398839567024169251 : Int) = (648828669130517631526164 : Int) * 9 * 52553541589556103217523259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH5)) = N3.frac (648828669130517631526164) (5839282398839567024169251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5839282398839567024169251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5839282398839567024169251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (648828669130517631526164 : Int) * 5839282398839567024169251 = (648828669130517631526164 : Int) * 5839282398839567024169251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH5)) = q11EdgeS001G002082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P06LogY ^ 2) 4 1 q11EdgeS001G002082P06LogH5 q11EdgeS001G002082P06LogH4 q11EdgeS001G002082P06LogH5_exact hBridge32
theorem q11EdgeS001G002082P06LogH3_exact : hsum (q11EdgeS001G002082P06LogY ^ 2) 3 3 = q11EdgeS001G002082P06LogH3 := by
  have hBridge1 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt2 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge6 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge8 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P06LogH3 = N3.frac (3099835803117129798718256409187996965793005730791) (21698230230343907098122961876047404895409714300637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P06LogH4 = N3.frac (648828669130517631526164) (5839282398839567024169251) := rfl
  have hInt19 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5839282398839567024169251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3099747175763415299731851696578200699344244900091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (175623335091659566225 : Int) * (648828669130517631526164 : Int) * (3099747175763415299731851696578200699344244900091 : Int) = (12661050530642712343530372828038064108690100 : Int) * 4777594689959645747047569 * 5839282398839567024169251 := rfl
  have hBridge23 : ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH4) = N3.frac (12661050530642712343530372828038064108690100) (3099747175763415299731851696578200699344244900091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3099747175763415299731851696578200699344244900091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21698230230343907098122961876047404895409714300637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3099747175763415299731851696578200699344244900091 + (12661050530642712343530372828038064108690100 : Int) * 7) * (21698230230343907098122961876047404895409714300637 : Int) = (3099835803117129798718256409187996965793005730791 : Int) * 7 * 3099747175763415299731851696578200699344244900091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH4)) = N3.frac (3099835803117129798718256409187996965793005730791) (21698230230343907098122961876047404895409714300637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21698230230343907098122961876047404895409714300637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21698230230343907098122961876047404895409714300637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3099835803117129798718256409187996965793005730791 : Int) * 21698230230343907098122961876047404895409714300637 = (3099835803117129798718256409187996965793005730791 : Int) * 21698230230343907098122961876047404895409714300637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH4)) = q11EdgeS001G002082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P06LogY ^ 2) 3 2 q11EdgeS001G002082P06LogH4 q11EdgeS001G002082P06LogH3 q11EdgeS001G002082P06LogH4_exact hBridge32
theorem q11EdgeS001G002082P06LogH2_exact : hsum (q11EdgeS001G002082P06LogY ^ 2) 2 4 = q11EdgeS001G002082P06LogH2 := by
  have hBridge1 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt2 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge6 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge8 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P06LogH2 = N3.frac (34556023849174270457063331511179506864249160235313891941612054117112223776) (172775582550021519257516980726429332174474493289132152785756868567343335755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P06LogH3 = N3.frac (3099835803117129798718256409187996965793005730791) (21698230230343907098122961876047404895409714300637) := rfl
  have hInt19 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21698230230343907098122961876047404895409714300637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34555116510004303851503396145285866434894898657826430557151373713468667151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (175623335091659566225 : Int) * (3099835803117129798718256409187996965793005730791 : Int) * (34555116510004303851503396145285866434894898657826430557151373713468667151 : Int) = (181467833993321111987073178728085870852315497492276892136080728711325 : Int) * 4777594689959645747047569 * 21698230230343907098122961876047404895409714300637 := rfl
  have hBridge23 : ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH3) = N3.frac (181467833993321111987073178728085870852315497492276892136080728711325) (34555116510004303851503396145285866434894898657826430557151373713468667151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34555116510004303851503396145285866434894898657826430557151373713468667151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172775582550021519257516980726429332174474493289132152785756868567343335755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34555116510004303851503396145285866434894898657826430557151373713468667151 + (181467833993321111987073178728085870852315497492276892136080728711325 : Int) * 5) * (172775582550021519257516980726429332174474493289132152785756868567343335755 : Int) = (34556023849174270457063331511179506864249160235313891941612054117112223776 : Int) * 5 * 34555116510004303851503396145285866434894898657826430557151373713468667151 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH3)) = N3.frac (34556023849174270457063331511179506864249160235313891941612054117112223776) (172775582550021519257516980726429332174474493289132152785756868567343335755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172775582550021519257516980726429332174474493289132152785756868567343335755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172775582550021519257516980726429332174474493289132152785756868567343335755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34556023849174270457063331511179506864249160235313891941612054117112223776 : Int) * 172775582550021519257516980726429332174474493289132152785756868567343335755 = (34556023849174270457063331511179506864249160235313891941612054117112223776 : Int) * 172775582550021519257516980726429332174474493289132152785756868567343335755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH3)) = q11EdgeS001G002082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P06LogY ^ 2) 2 3 q11EdgeS001G002082P06LogH3 q11EdgeS001G002082P06LogH2 q11EdgeS001G002082P06LogH3_exact hBridge32
theorem q11EdgeS001G002082P06LogH1_exact : hsum (q11EdgeS001G002082P06LogY ^ 2) 1 5 = q11EdgeS001G002082P06LogH1 := by
  have hBridge1 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt2 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge6 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge8 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P06LogH1 = N3.frac (55031327485208995797720646024086871259416288908598028400723878253275604363655715223745439933215093) (165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P06LogH2 = N3.frac (34556023849174270457063331511179506864249160235313891941612054117112223776) (172775582550021519257516980726429332174474493289132152785756868567343335755) := rfl
  have hInt19 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172775582550021519257516980726429332174474493289132152785756868567343335755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (175623335091659566225 : Int) * (34556023849174270457063331511179506864249160235313891941612054117112223776 : Int) * (165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 : Int) = (1213768831179782506067501008145838446564583425752339692420984896466482643282628948190658313120 : Int) * 4777594689959645747047569 * 172775582550021519257516980726429332174474493289132152785756868567343335755 := rfl
  have hBridge23 : ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH2) = N3.frac (1213768831179782506067501008145838446564583425752339692420984896466482643282628948190658313120) (165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 + (1213768831179782506067501008145838446564583425752339692420984896466482643282628948190658313120 : Int) * 3) * (165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 : Int) = (55031327485208995797720646024086871259416288908598028400723878253275604363655715223745439933215093 : Int) * 3 * 165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH2)) = N3.frac (55031327485208995797720646024086871259416288908598028400723878253275604363655715223745439933215093) (165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55031327485208995797720646024086871259416288908598028400723878253275604363655715223745439933215093 : Int) * 165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 = (55031327485208995797720646024086871259416288908598028400723878253275604363655715223745439933215093 : Int) * 165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH2)) = q11EdgeS001G002082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P06LogY ^ 2) 1 4 q11EdgeS001G002082P06LogH2 q11EdgeS001G002082P06LogH1 q11EdgeS001G002082P06LogH2_exact hBridge32
theorem q11EdgeS001G002082P06LogH0_exact : hsum (q11EdgeS001G002082P06LogY ^ 2) 0 6 = q11EdgeS001G002082P06LogH0 := by
  have hBridge1 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt2 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge6 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge8 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P06LogH0 = N3.frac (788744402022993835812143206094185140755554668856080469731979797281993536355918764371221333958856770649194554189743931894836) (788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P06LogH1 = N3.frac (55031327485208995797720646024086871259416288908598028400723878253275604363655715223745439933215093) (165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919) := rfl
  have hInt19 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (175623335091659566225 : Int) * (55031327485208995797720646024086871259416288908598028400723878253275604363655715223745439933215093 : Int) * (788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 : Int) = (9664785267473714620076861911391548918588912332807012410221217869074817469180722080751845364764047749095443394003033925 : Int) * 4777594689959645747047569 * 165090341149133448045643735569236176262909172975516828183094371805137413643037297784391747824705919 := rfl
  have hBridge23 : ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH1) = N3.frac (9664785267473714620076861911391548918588912332807012410221217869074817469180722080751845364764047749095443394003033925) (788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 + (9664785267473714620076861911391548918588912332807012410221217869074817469180722080751845364764047749095443394003033925 : Int) * 1) * (788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 : Int) = (788744402022993835812143206094185140755554668856080469731979797281993536355918764371221333958856770649194554189743931894836 : Int) * 1 * 788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH1)) = N3.frac (788744402022993835812143206094185140755554668856080469731979797281993536355918764371221333958856770649194554189743931894836) (788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (788744402022993835812143206094185140755554668856080469731979797281993536355918764371221333958856770649194554189743931894836 : Int) * 788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 = (788744402022993835812143206094185140755554668856080469731979797281993536355918764371221333958856770649194554189743931894836 : Int) * 788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P06LogY ^ 2) * q11EdgeS001G002082P06LogH1)) = q11EdgeS001G002082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P06LogY ^ 2) 0 5 q11EdgeS001G002082P06LogH1 q11EdgeS001G002082P06LogH0 q11EdgeS001G002082P06LogH1_exact hBridge32
theorem q11EdgeS001G002082P06LogP0_exact : (q11EdgeS001G002082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P06LogP0 := by
  have hBridge1 : q11EdgeS001G002082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082P06LogP1_exact : (q11EdgeS001G002082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P06LogP1 := by
  have hBridge1 : q11EdgeS001G002082P06LogP1 = N3.frac (175623335091659566225) (4777594689959645747047569) := rfl
  have hBridge2 : q11EdgeS001G002082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt4 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge8 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge10 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (175623335091659566225 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 1 * 4777594689959645747047569 := rfl
  have hBridge15 : (q11EdgeS001G002082P06LogP0 * (q11EdgeS001G002082P06LogY ^ 2)) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175623335091659566225 : Int) * 4777594689959645747047569 = (175623335091659566225 : Int) * 4777594689959645747047569 := rfl
  have hBridge19 : (q11EdgeS001G002082P06LogP0 * (q11EdgeS001G002082P06LogY ^ 2)) = q11EdgeS001G002082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P06LogY ^ 2) 0 q11EdgeS001G002082P06LogP0 q11EdgeS001G002082P06LogP1 q11EdgeS001G002082P06LogP0_exact hBridge19
theorem q11EdgeS001G002082P06LogP2_exact : (q11EdgeS001G002082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P06LogP2 := by
  have hBridge1 : q11EdgeS001G002082P06LogP2 = N3.frac (30843555828717342418577196830555160750625) (22825411021530603570752726129348568786080348809761) := rfl
  have hBridge2 : q11EdgeS001G002082P06LogP1 = N3.frac (175623335091659566225) (4777594689959645747047569) := rfl
  have hBridge3 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt4 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge8 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge10 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge9.trans hBridge8
  have hInt11 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22825411021530603570752726129348568786080348809761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175623335091659566225 : Int) * (175623335091659566225 : Int) * (22825411021530603570752726129348568786080348809761 : Int) = (30843555828717342418577196830555160750625 : Int) * 4777594689959645747047569 * 4777594689959645747047569 := rfl
  have hBridge15 : (q11EdgeS001G002082P06LogP1 * (q11EdgeS001G002082P06LogY ^ 2)) = N3.frac (30843555828717342418577196830555160750625) (22825411021530603570752726129348568786080348809761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22825411021530603570752726129348568786080348809761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22825411021530603570752726129348568786080348809761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30843555828717342418577196830555160750625 : Int) * 22825411021530603570752726129348568786080348809761 = (30843555828717342418577196830555160750625 : Int) * 22825411021530603570752726129348568786080348809761 := rfl
  have hBridge19 : (q11EdgeS001G002082P06LogP1 * (q11EdgeS001G002082P06LogY ^ 2)) = q11EdgeS001G002082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P06LogY ^ 2) 1 q11EdgeS001G002082P06LogP1 q11EdgeS001G002082P06LogP2 q11EdgeS001G002082P06LogP1_exact hBridge19
theorem q11EdgeS001G002082P06LogP3_exact : (q11EdgeS001G002082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P06LogP3 := by
  have hBridge1 : q11EdgeS001G002082P06LogP3 = N3.frac (5416848140725135395984295266555105475650996694712432897640625) (109050562492610984882017211211746305762070913946127566563477711848998521009) := rfl
  have hBridge2 : q11EdgeS001G002082P06LogP2 = N3.frac (30843555828717342418577196830555160750625) (22825411021530603570752726129348568786080348809761) := rfl
  have hBridge3 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt4 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge8 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge10 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge9.trans hBridge8
  have hInt11 : (22825411021530603570752726129348568786080348809761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109050562492610984882017211211746305762070913946127566563477711848998521009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30843555828717342418577196830555160750625 : Int) * (175623335091659566225 : Int) * (109050562492610984882017211211746305762070913946127566563477711848998521009 : Int) = (5416848140725135395984295266555105475650996694712432897640625 : Int) * 22825411021530603570752726129348568786080348809761 * 4777594689959645747047569 := rfl
  have hBridge15 : (q11EdgeS001G002082P06LogP2 * (q11EdgeS001G002082P06LogY ^ 2)) = N3.frac (5416848140725135395984295266555105475650996694712432897640625) (109050562492610984882017211211746305762070913946127566563477711848998521009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109050562492610984882017211211746305762070913946127566563477711848998521009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109050562492610984882017211211746305762070913946127566563477711848998521009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5416848140725135395984295266555105475650996694712432897640625 : Int) * 109050562492610984882017211211746305762070913946127566563477711848998521009 = (5416848140725135395984295266555105475650996694712432897640625 : Int) * 109050562492610984882017211211746305762070913946127566563477711848998521009 := rfl
  have hBridge19 : (q11EdgeS001G002082P06LogP2 * (q11EdgeS001G002082P06LogY ^ 2)) = q11EdgeS001G002082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P06LogY ^ 2) 2 q11EdgeS001G002082P06LogP2 q11EdgeS001G002082P06LogP3 q11EdgeS001G002082P06LogP2_exact hBridge19
theorem q11EdgeS001G002082P06LogP4_exact : (q11EdgeS001G002082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P06LogP4 := by
  have hBridge1 : q11EdgeS001G002082P06LogP4 = N3.frac (951324936159203547454871209687435695955351053556666987973610544496534513437890625) (520999388301810751624563996666550530284245831598059600629765355177251837860494329371522009368877121) := rfl
  have hBridge2 : q11EdgeS001G002082P06LogP3 = N3.frac (5416848140725135395984295266555105475650996694712432897640625) (109050562492610984882017211211746305762070913946127566563477711848998521009) := rfl
  have hBridge3 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt4 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge8 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge10 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge9.trans hBridge8
  have hInt11 : (109050562492610984882017211211746305762070913946127566563477711848998521009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (520999388301810751624563996666550530284245831598059600629765355177251837860494329371522009368877121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5416848140725135395984295266555105475650996694712432897640625 : Int) * (175623335091659566225 : Int) * (520999388301810751624563996666550530284245831598059600629765355177251837860494329371522009368877121 : Int) = (951324936159203547454871209687435695955351053556666987973610544496534513437890625 : Int) * 109050562492610984882017211211746305762070913946127566563477711848998521009 * 4777594689959645747047569 := rfl
  have hBridge15 : (q11EdgeS001G002082P06LogP3 * (q11EdgeS001G002082P06LogY ^ 2)) = N3.frac (951324936159203547454871209687435695955351053556666987973610544496534513437890625) (520999388301810751624563996666550530284245831598059600629765355177251837860494329371522009368877121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520999388301810751624563996666550530284245831598059600629765355177251837860494329371522009368877121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (520999388301810751624563996666550530284245831598059600629765355177251837860494329371522009368877121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (951324936159203547454871209687435695955351053556666987973610544496534513437890625 : Int) * 520999388301810751624563996666550530284245831598059600629765355177251837860494329371522009368877121 = (951324936159203547454871209687435695955351053556666987973610544496534513437890625 : Int) * 520999388301810751624563996666550530284245831598059600629765355177251837860494329371522009368877121 := rfl
  have hBridge19 : (q11EdgeS001G002082P06LogP3 * (q11EdgeS001G002082P06LogY ^ 2)) = q11EdgeS001G002082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P06LogY ^ 2) 3 q11EdgeS001G002082P06LogP3 q11EdgeS001G002082P06LogP4 q11EdgeS001G002082P06LogP3_exact hBridge19
theorem q11EdgeS001G002082P06LogP5_exact : (q11EdgeS001G002082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P06LogP5 := by
  have hBridge1 : q11EdgeS001G002082P06LogP5 = N3.frac (167074858044139448935233658541986462364916136845233932448931215390085721448203081445192863166494140625) (2489123911022954623242832732512240533210552823718580286244875415371197976023938296451183914981539709144821382796922502768849) := rfl
  have hBridge2 : q11EdgeS001G002082P06LogP4 = N3.frac (951324936159203547454871209687435695955351053556666987973610544496534513437890625) (520999388301810751624563996666550530284245831598059600629765355177251837860494329371522009368877121) := rfl
  have hBridge3 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt4 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge8 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge10 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge9.trans hBridge8
  have hInt11 : (520999388301810751624563996666550530284245831598059600629765355177251837860494329371522009368877121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2489123911022954623242832732512240533210552823718580286244875415371197976023938296451183914981539709144821382796922502768849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (951324936159203547454871209687435695955351053556666987973610544496534513437890625 : Int) * (175623335091659566225 : Int) * (2489123911022954623242832732512240533210552823718580286244875415371197976023938296451183914981539709144821382796922502768849 : Int) = (167074858044139448935233658541986462364916136845233932448931215390085721448203081445192863166494140625 : Int) * 520999388301810751624563996666550530284245831598059600629765355177251837860494329371522009368877121 * 4777594689959645747047569 := rfl
  have hBridge15 : (q11EdgeS001G002082P06LogP4 * (q11EdgeS001G002082P06LogY ^ 2)) = N3.frac (167074858044139448935233658541986462364916136845233932448931215390085721448203081445192863166494140625) (2489123911022954623242832732512240533210552823718580286244875415371197976023938296451183914981539709144821382796922502768849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2489123911022954623242832732512240533210552823718580286244875415371197976023938296451183914981539709144821382796922502768849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2489123911022954623242832732512240533210552823718580286244875415371197976023938296451183914981539709144821382796922502768849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167074858044139448935233658541986462364916136845233932448931215390085721448203081445192863166494140625 : Int) * 2489123911022954623242832732512240533210552823718580286244875415371197976023938296451183914981539709144821382796922502768849 = (167074858044139448935233658541986462364916136845233932448931215390085721448203081445192863166494140625 : Int) * 2489123911022954623242832732512240533210552823718580286244875415371197976023938296451183914981539709144821382796922502768849 := rfl
  have hBridge19 : (q11EdgeS001G002082P06LogP4 * (q11EdgeS001G002082P06LogY ^ 2)) = q11EdgeS001G002082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P06LogY ^ 2) 4 q11EdgeS001G002082P06LogP4 q11EdgeS001G002082P06LogP5 q11EdgeS001G002082P06LogP4_exact hBridge19
theorem q11EdgeS001G002082P06LogP6_exact : (q11EdgeS001G002082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P06LogP6 := by
  have hBridge1 : q11EdgeS001G002082P06LogP6 = N3.frac (29342243779677356242497207910208955306356804038266862833582899439330167504131756314189863598473085183828117258691650390625) (11892025179954853740180543579058260707418063852741236448908285621788510852361727984609056692879318205403633903348414624273076429871949473469414378081) := rfl
  have hBridge2 : q11EdgeS001G002082P06LogP5 = N3.frac (167074858044139448935233658541986462364916136845233932448931215390085721448203081445192863166494140625) (2489123911022954623242832732512240533210552823718580286244875415371197976023938296451183914981539709144821382796922502768849) := rfl
  have hBridge3 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hInt4 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge8 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge10 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge9.trans hBridge8
  have hInt11 : (2489123911022954623242832732512240533210552823718580286244875415371197976023938296451183914981539709144821382796922502768849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11892025179954853740180543579058260707418063852741236448908285621788510852361727984609056692879318205403633903348414624273076429871949473469414378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167074858044139448935233658541986462364916136845233932448931215390085721448203081445192863166494140625 : Int) * (175623335091659566225 : Int) * (11892025179954853740180543579058260707418063852741236448908285621788510852361727984609056692879318205403633903348414624273076429871949473469414378081 : Int) = (29342243779677356242497207910208955306356804038266862833582899439330167504131756314189863598473085183828117258691650390625 : Int) * 2489123911022954623242832732512240533210552823718580286244875415371197976023938296451183914981539709144821382796922502768849 * 4777594689959645747047569 := rfl
  have hBridge15 : (q11EdgeS001G002082P06LogP5 * (q11EdgeS001G002082P06LogY ^ 2)) = N3.frac (29342243779677356242497207910208955306356804038266862833582899439330167504131756314189863598473085183828117258691650390625) (11892025179954853740180543579058260707418063852741236448908285621788510852361727984609056692879318205403633903348414624273076429871949473469414378081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11892025179954853740180543579058260707418063852741236448908285621788510852361727984609056692879318205403633903348414624273076429871949473469414378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11892025179954853740180543579058260707418063852741236448908285621788510852361727984609056692879318205403633903348414624273076429871949473469414378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29342243779677356242497207910208955306356804038266862833582899439330167504131756314189863598473085183828117258691650390625 : Int) * 11892025179954853740180543579058260707418063852741236448908285621788510852361727984609056692879318205403633903348414624273076429871949473469414378081 = (29342243779677356242497207910208955306356804038266862833582899439330167504131756314189863598473085183828117258691650390625 : Int) * 11892025179954853740180543579058260707418063852741236448908285621788510852361727984609056692879318205403633903348414624273076429871949473469414378081 := rfl
  have hBridge19 : (q11EdgeS001G002082P06LogP5 * (q11EdgeS001G002082P06LogY ^ 2)) = q11EdgeS001G002082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P06LogY ^ 2) 5 q11EdgeS001G002082P06LogP5 q11EdgeS001G002082P06LogP6 q11EdgeS001G002082P06LogP5_exact hBridge19
def q11EdgeS001G002082P06LogPositive : QI := ⟨((374395288743 : Rat) / 549755813888), ((46799411093 : Rat) / 68719476736)⟩
theorem q11EdgeS001G002082P06LogPositive_exact : logPos q11EdgeS001G002082P06LogArgument q11EdgeS001G002082P06LogK = q11EdgeS001G002082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082P06LogArgument q11EdgeS001G002082P06LogK q11EdgeS001G002082P06LogDown q11EdgeS001G002082P06LogUp q11EdgeS001G002082P06LogY q11EdgeS001G002082P06LogH0 q11EdgeS001G002082P06LogP6 q11EdgeS001G002082P06LogPositive
    q11EdgeS001G002082P06LogDown_exact q11EdgeS001G002082P06LogUp_exact q11EdgeS001G002082P06LogY_exact q11EdgeS001G002082P06LogH0_exact q11EdgeS001G002082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P06LogDown = N3.frac (1086259332311) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082P06LogUp = N3.frac (135782416539) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G002082P06LogY = N3.frac (-13252295465) (2185770960087) := rfl
  have hBridge7 : q11EdgeS001G002082P06LogH0 = N3.frac (788744402022993835812143206094185140755554668856080469731979797281993536355918764371221333958856770649194554189743931894836) (788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911) := rfl
  have hBridge8 : q11EdgeS001G002082P06LogP6 = N3.frac (29342243779677356242497207910208955306356804038266862833582899439330167504131756314189863598473085183828117258691650390625) (11892025179954853740180543579058260707418063852741236448908285621788510852361727984609056692879318205403633903348414624273076429871949473469414378081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086259332311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086259332310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185770960087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185770960086 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13252295465 : Int) * 1 < (0 : Int) * 2185770960087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13252295464 rfl
  have hBridge16 : q11EdgeS001G002082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G002082P06LogY) = N3.frac (13252295465) (2185770960087) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13252295465) (2185770960087))
  have hInt18 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13252295465 : Int) * (788744402022993835812143206094185140755554668856080469731979797281993536355918764371221333958856770649194554189743931894836 : Int) * (1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257 : Int) = (-10452673861973458036056220002052530103705223811641011946704185632991782268008854866985140060534208078258866096391440258161203979718740 : Int) * 2185770960087 * 788734737237726362097523129232273749206636079943747662719569576064124461538449583649140582113492006601445458746349928860911 := rfl
  have hBridge22 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogH0) = N3.frac (-10452673861973458036056220002052530103705223811641011946704185632991782268008854866985140060534208078258866096391440258161203979718740) (1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10452673861973458036056220002052530103705223811641011946704185632991782268008854866985140060534208078258866096391440258161203979718740 : Int) * (1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257 : Int) = (-20905347723946916072112440004105060207410447623282023893408371265983564536017709733970280121068416156517732192782880516322407959437480 : Int) * 1 * 1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogH0)) = N3.frac (-20905347723946916072112440004105060207410447623282023893408371265983564536017709733970280121068416156517732192782880516322407959437480) (1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11892025179954853740180543579058260707418063852741236448908285621788510852361727984609056692879318205403633903348414624273076429871949473469414378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25993243294968699606990089587515717693761529230292882579705741986545891131832712888333273406950240450251078748280527597366713642586341327095596000007749378653047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13252295465 : Int) * (29342243779677356242497207910208955306356804038266862833582899439330167504131756314189863598473085183828117258691650390625 : Int) * (25993243294968699606990089587515717693761529230292882579705741986545891131832712888333273406950240450251078748280527597366713642586341327095596000007749378653047 : Int) = (388852084174342687295635188663624265608819959828217632789267707941386221452695642965023444515013447706204049686847590305045166015625 : Int) * 2185770960087 * 11892025179954853740180543579058260707418063852741236448908285621788510852361727984609056692879318205403633903348414624273076429871949473469414378081 := rfl
  have hBridge32 : ((-q11EdgeS001G002082P06LogY) * q11EdgeS001G002082P06LogP6) = N3.frac (388852084174342687295635188663624265608819959828217632789267707941386221452695642965023444515013447706204049686847590305045166015625) (25993243294968699606990089587515717693761529230292882579705741986545891131832712888333273406950240450251078748280527597366713642586341327095596000007749378653047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185770960087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13252295465 : Int) * (-13252295465 : Int) * (4777594689959645747047569 : Int) = (175623335091659566225 : Int) * 2185770960087 * 2185770960087 := rfl
  have hBridge37 : (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) = N3.frac (175623335091659566225) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G002082P06LogY ^ 2) = (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogY) := pow_two q11EdgeS001G002082P06LogY
  have hBridge39 : (q11EdgeS001G002082P06LogY ^ 2) = N3.frac (175623335091659566225) (4777594689959645747047569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4777594689959645747047569 - (175623335091659566225 : Int) * 1) * (4777594689959645747047569 : Int) = (4777419066624554087481344 : Int) * 1 * 4777594689959645747047569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G002082P06LogY ^ 2)) = N3.frac (4777419066624554087481344) (4777594689959645747047569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25993243294968699606990089587515717693761529230292882579705741986545891131832712888333273406950240450251078748280527597366713642586341327095596000007749378653047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4777594689959645747047569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25992287789034530486444839751944227358064298743902923764490388394641471110953767522167383909838870711868359185879117727391602174271751026111991948964343024975872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4777419066624554087481344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (388852084174342687295635188663624265608819959828217632789267707941386221452695642965023444515013447706204049686847590305045166015625 : Int) * 4777594689959645747047569 * (25992287789034530486444839751944227358064298743902923764490388394641471110953767522167383909838870711868359185879117727391602174271751026111991948964343024975872 : Int) = (388852084174342687295635188663624265608819959828217632789267707941386221452695642965023444515013447706204049686847590305045166015625 : Int) * 25993243294968699606990089587515717693761529230292882579705741986545891131832712888333273406950240450251078748280527597366713642586341327095596000007749378653047 * (4777419066624554087481344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G002082P06LogY) * q11EdgeS001G002082P06LogP6) / ((1 : Rat) - (q11EdgeS001G002082P06LogY ^ 2))) = N3.frac (388852084174342687295635188663624265608819959828217632789267707941386221452695642965023444515013447706204049686847590305045166015625) (25992287789034530486444839751944227358064298743902923764490388394641471110953767522167383909838870711868359185879117727391602174271751026111991948964343024975872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25992287789034530486444839751944227358064298743902923764490388394641471110953767522167383909838870711868359185879117727391602174271751026111991948964343024975872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12996143894517265243222419875972113679032149371951461882245194197320735555476883761083691954919435355934179592939558863695801087135875513055995974482171512487936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (388852084174342687295635188663624265608819959828217632789267707941386221452695642965023444515013447706204049686847590305045166015625 : Int) * (12996143894517265243222419875972113679032149371951461882245194197320735555476883761083691954919435355934179592939558863695801087135875513055995974482171512487936 : Int) = (388852084174342687295635188663624265608819959828217632789267707941386221452695642965023444515013447706204049686847590305045166015625 : Int) * 1 * 25992287789034530486444839751944227358064298743902923764490388394641471110953767522167383909838870711868359185879117727391602174271751026111991948964343024975872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G002082P06LogY) * q11EdgeS001G002082P06LogP6) / ((1 : Rat) - (q11EdgeS001G002082P06LogY ^ 2)))) = N3.frac (388852084174342687295635188663624265608819959828217632789267707941386221452695642965023444515013447706204049686847590305045166015625) (12996143894517265243222419875972113679032149371951461882245194197320735555476883761083691954919435355934179592939558863695801087135875513055995974482171512487936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G002082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G002082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G002082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G002082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((135782416539 : Int) * 1099511627776 - (1086259332311 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G002082P06LogUp - q11EdgeS001G002082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086259332311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086259332311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086259332311 : Int) = (1 : Int) * 1099511627776 * (1086259332311 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G002082P06LogUp - q11EdgeS001G002082P06LogDown) / q11EdgeS001G002082P06LogDown) = N3.frac (1) (1086259332311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12996143894517265243222419875972113679032149371951461882245194197320735555476883761083691954919435355934179592939558863695801087135875513055995974482171512487936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20905347723946916072112440004105060207410447623282023893408371265983564536017709733970280121068416156517732192782880516322407959437480 : Int) * 12996143894517265243222419875972113679032149371951461882245194197320735555476883761083691954919435355934179592939558863695801087135875513055995974482171512487936 - (388852084174342687295635188663624265608819959828217632789267707941386221452695642965023444515013447706204049686847590305045166015625 : Int) * 1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257) * (1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072 : Int) = (-12134643227512226971301631679860212212010000035603441465263291925568755126190327664956390146129554521431713805369592876174237168560617195916595804743178259537205 : Int) * 1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257 * 12996143894517265243222419875972113679032149371951461882245194197320735555476883761083691954919435355934179592939558863695801087135875513055995974482171512487936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P06LogY) * q11EdgeS001G002082P06LogP6) / ((1 : Rat) - (q11EdgeS001G002082P06LogY ^ 2))))) = N3.frac (-12134643227512226971301631679860212212010000035603441465263291925568755126190327664956390146129554521431713805369592876174237168560617195916595804743178259537205) (1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G002082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (477172412814058982719481625771452309267747641391879351107063271138046568761692070771906032814405690387216486290143028499878255705577094319015355126918414336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12134643227512226971301631679860212212010000035603441465263291925568755126190327664956390146129554521431713805369592876174237168560617195916595804743178259537205 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072) * (477172412814058982719481625771452309267747641391879351107063271138046568761692070771906032814405690387216486290143028499878255705577094319015355126918414336000000000000000000000 : Int) = (324964463790635575439267294017312934366445859730699001777391171386545935797080921954273931396979265016725450896169121285040252098942148858418451397441868356382875989654643836487 : Int) * 1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P06LogY) * q11EdgeS001G002082P06LogP6) / ((1 : Rat) - (q11EdgeS001G002082P06LogY ^ 2))))) + ((q11EdgeS001G002082P06LogK : Rat) * L2.lo)) = N3.frac (324964463790635575439267294017312934366445859730699001777391171386545935797080921954273931396979265016725450896169121285040252098942148858418451397441868356382875989654643836487) (477172412814058982719481625771452309267747641391879351107063271138046568761692070771906032814405690387216486290143028499878255705577094319015355126918414336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12996143894517265243222419875972113679032149371951461882245194197320735555476883761083691954919435355934179592939558863695801087135875513055995974482171512487936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20905347723946916072112440004105060207410447623282023893408371265983564536017709733970280121068416156517732192782880516322407959437480 : Int) * 12996143894517265243222419875972113679032149371951461882245194197320735555476883761083691954919435355934179592939558863695801087135875513055995974482171512487936 + (388852084174342687295635188663624265608819959828217632789267707941386221452695642965023444515013447706204049686847590305045166015625 : Int) * 1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257) * (1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072 : Int) = (-12134643227512226971301631619976991249161226192075622411065155021810481312644812215409163123156076417716584788755982420862166221805193544142066897766222693130955 : Int) * 1723993483866072820838892937306715568029395999010259413695415849717076898973958851518227427118641482865441582325975435413177586755459257 * 12996143894517265243222419875972113679032149371951461882245194197320735555476883761083691954919435355934179592939558863695801087135875513055995974482171512487936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P06LogY) * q11EdgeS001G002082P06LogP6) / ((1 : Rat) - (q11EdgeS001G002082P06LogY ^ 2))))) = N3.frac (-12134643227512226971301631619976991249161226192075622411065155021810481312644812215409163123156076417716584788755982420862166221805193544142066897766222693130955) (1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086259332311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12134643227512226971301631619976991249161226192075622411065155021810481312644812215409163123156076417716584788755982420862166221805193544142066897766222693130955 : Int) * 1086259332311 + (1 : Int) * 1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072) * (1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072 : Int) = (-12134643226590989242785321400457925380110148370807624964553077223552612115406468658025027155837198650236447240238600338599474825271460787784516427232623177229003 : Int) * 1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072 * 1086259332311 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P06LogY) * q11EdgeS001G002082P06LogP6) / ((1 : Rat) - (q11EdgeS001G002082P06LogY ^ 2))))) + ((q11EdgeS001G002082P06LogUp - q11EdgeS001G002082P06LogDown) / q11EdgeS001G002082P06LogDown)) = N3.frac (-12134643226590989242785321400457925380110148370807624964553077223552612115406468658025027155837198650236447240238600338599474825271460787784516427232623177229003) (1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G002082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (477172412814058982719481625771452309267747641391879351107063271138046568761692070771906032814405690387216486290143028499878255705577094319015355126918414336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12134643226590989242785321400457925380110148370807624964553077223552612115406468658025027155837198650236447240238600338599474825271460787784516427232623177229003 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072) * (477172412814058982719481625771452309267747641391879351107063271138046568761692070771906032814405690387216486290143028499878255705577094319015355126918414336000000000000000000000 : Int) = (324964463791074855820239685794008241266292879877662917246558733014723772012918752955615302755881278757645856687289549875806059332726587201770128367551816274709021967645331782073 : Int) * 1000703079877829423728126330449852753285475501640262564932879953193696637771720049603444280528796522406931828656346032504576683709462414505311690035127206461571072 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P06LogY) * q11EdgeS001G002082P06LogP6) / ((1 : Rat) - (q11EdgeS001G002082P06LogY ^ 2))))) + ((q11EdgeS001G002082P06LogUp - q11EdgeS001G002082P06LogDown) / q11EdgeS001G002082P06LogDown)) + ((q11EdgeS001G002082P06LogK : Rat) * L2.hi)) = N3.frac (324964463791074855820239685794008241266292879877662917246558733014723772012918752955615302755881278757645856687289549875806059332726587201770128367551816274709021967645331782073) (477172412814058982719481625771452309267747641391879351107063271138046568761692070771906032814405690387216486290143028499878255705577094319015355126918414336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (477172412814058982719481625771452309267747641391879351107063271138046568761692070771906032814405690387216486290143028499878255705577094319015355126918414336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748790577486 : Int) * 477172412814058982719481625771452309267747641391879351107063271138046568761692070771906032814405690387216486290143028499878255705577094319015355126918414336000000000000000000000 ≤ (324964463790635575439267294017312934366445859730699001777391171386545935797080921954273931396979265016725450896169121285040252098942148858418451397441868356382875989654643836487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369520806656887369762615881324912315936852296260823836914430125417418939335845254469522562931540658838468446741381092515835852945573980567840304600380419581524380733346951462912 rfl
  have hInt115 : (324964463790635575439267294017312934366445859730699001777391171386545935797080921954273931396979265016725450896169121285040252098942148858418451397441868356382875989654643836487 : Int) * 1099511627776 < ((748790577486 : Int)+1) * 477172412814058982719481625771452309267747641391879351107063271138046568761692070771906032814405690387216486290143028499878255705577094319015355126918414336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107651606157171612956865744446539993330895345131055514192633145720627629425846816302383469882865031548748039548761935984042402760003113751175050526537994754475619266653048537087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P06LogY) * q11EdgeS001G002082P06LogP6) / ((1 : Rat) - (q11EdgeS001G002082P06LogY ^ 2))))) + ((q11EdgeS001G002082P06LogK : Rat) * L2.lo))) = N3.frac (748790577486) 1099511627776 := root129_rdn_cert (748790577486 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (477172412814058982719481625771452309267747641391879351107063271138046568761692070771906032814405690387216486290143028499878255705577094319015355126918414336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748790577488 : Int)-1) * 477172412814058982719481625771452309267747641391879351107063271138046568761692070771906032814405690387216486290143028499878255705577094319015355126918414336000000000000000000000 < (324964463791074855820239685794008241266292879877662917246558733014723772012918752955615302755881278757645856687289549875806059332726587201770128367551816274709021967645331782073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375342280575844287153387846984141333840466096707836911301976420760750006500200445976074766480849480300531447130920538036921180836508019273745482842825470766661153554671125659647 rfl
  have hInt119 : (324964463791074855820239685794008241266292879877662917246558733014723772012918752955615302755881278757645856687289549875806059332726587201770128367551816274709021967645331782073 : Int) * 1099511627776 ≤ (748790577488 : Int) * 477172412814058982719481625771452309267747641391879351107063271138046568761692070771906032814405690387216486290143028499878255705577094319015355126918414336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101830132238214695566093778787310975427281544684042439805086850377296562261491624795831266333556210086685039159222490462957074869069075045269872284092943569338846445328874340352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P06LogY) * q11EdgeS001G002082P06LogP6) / ((1 : Rat) - (q11EdgeS001G002082P06LogY ^ 2))))) + ((q11EdgeS001G002082P06LogUp - q11EdgeS001G002082P06LogDown) / q11EdgeS001G002082P06LogDown)) + ((q11EdgeS001G002082P06LogK : Rat) * L2.hi))) = N3.frac (748790577488) 1099511627776 := root129_rup_cert (748790577488 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G002082P06LogPositive.lo = N3.frac (374395288743) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G002082P06LogPositive.hi = N3.frac (46799411093) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748790577486 : Int) * 549755813888 = (374395288743 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P06LogY) * q11EdgeS001G002082P06LogP6) / ((1 : Rat) - (q11EdgeS001G002082P06LogY ^ 2))))) + ((q11EdgeS001G002082P06LogK : Rat) * L2.lo))) = q11EdgeS001G002082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748790577488 : Int) * 68719476736 = (46799411093 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G002082P06LogY * q11EdgeS001G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P06LogY) * q11EdgeS001G002082P06LogP6) / ((1 : Rat) - (q11EdgeS001G002082P06LogY ^ 2))))) + ((q11EdgeS001G002082P06LogUp - q11EdgeS001G002082P06LogDown) / q11EdgeS001G002082P06LogDown)) + ((q11EdgeS001G002082P06LogK : Rat) * L2.hi))) = q11EdgeS001G002082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G002082P06LogValue : QI := ⟨((374395288743 : Rat) / 549755813888), ((46799411093 : Rat) / 68719476736)⟩
theorem q11EdgeS001G002082P06LogValue_exact : logI q11EdgeS001G002082P06LogArgument = q11EdgeS001G002082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082P06LogArgument q11EdgeS001G002082P06LogK q11EdgeS001G002082P06LogPositive q11EdgeS001G002082P06LogValue q11EdgeS001G002082P06LogK_exact q11EdgeS001G002082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P06LogArgument = N3.frac (3093903872924323713246195902108495894617681) (1565824652692350529045644796730592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt7 : (0 : Int) * 1565824652692350529045644796730592025000000 < (3093903872924323713246195902108495894617681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3093903872924323713246195902108495894617680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P06LogPositive.lo = N3.frac (374395288743) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G002082P06LogPositive.hi = N3.frac (46799411093) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G002082P06LogValue.lo = N3.frac (374395288743) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G002082P06LogValue.hi = N3.frac (46799411093) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374395288743 : Int) * 549755813888 = (374395288743 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G002082P06LogPositive.lo = q11EdgeS001G002082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46799411093 : Int) * 68719476736 = (46799411093 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G002082P06LogPositive.hi = q11EdgeS001G002082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082P06AtanMagnitude : Rat := ((1756471206590308243209 : Rat) / 93342237725000000000)
def q11EdgeS001G002082P06AtanReduced : Rat := ((93342237725000000000 : Rat) / 1756471206590308243209)
def q11EdgeS001G002082P06AtanRatio : Rat := ((93342237725000000000 : Rat) / 1756471206590308243209)
def q11EdgeS001G002082P06AtanDown : Rat := ((58430149811 : Rat) / 1099511627776)
def q11EdgeS001G002082P06AtanUp : Rat := ((14607537453 : Rat) / 274877906944)
def q11EdgeS001G002082P06AtanIndex : Nat := 0
theorem q11EdgeS001G002082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082P06AtanArgument = q11EdgeS001G002082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082P06AtanArgument = N3.frac (1756471206590308243209) (93342237725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (0 : Int) * 93342237725000000000 ≤ (1756471206590308243209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756471206590308243209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082P06AtanMagnitude = N3.frac (1756471206590308243209) (93342237725000000000) := rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1756471206590308243209 : Int) * 93342237725000000000 = (1756471206590308243209 : Int) * 93342237725000000000 := rfl
  have hBridge11 : q11EdgeS001G002082P06AtanArgument = q11EdgeS001G002082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082P06AtanMagnitude = q11EdgeS001G002082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G002082P06AtanMagnitude = N3.frac (1756471206590308243209) (93342237725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (1 : Int) * 93342237725000000000 < (1756471206590308243209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1663128968865308243208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1756471206590308243209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1756471206590308243209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93342237725000000000 * (1756471206590308243209 : Int) = (93342237725000000000 : Int) * 1 * (1756471206590308243209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082P06AtanMagnitude) = N3.frac (93342237725000000000) (1756471206590308243209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082P06AtanReduced = N3.frac (93342237725000000000) (1756471206590308243209) := rfl
  have hInt14 : (1756471206590308243209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1756471206590308243209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93342237725000000000 : Int) * 1756471206590308243209 = (93342237725000000000 : Int) * 1756471206590308243209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082P06AtanMagnitude) = q11EdgeS001G002082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082P06AtanIndex_exact : atIdx q11EdgeS001G002082P06AtanReduced = q11EdgeS001G002082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G002082P06AtanReduced = N3.frac (93342237725000000000) (1756471206590308243209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1756471206590308243209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1756471206590308243208 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (93342237725000000000 : Int) * 8 < (1 : Int) * 1756471206590308243209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009733304790308243208 rfl
  have hBridge13 : q11EdgeS001G002082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082P06AtanIndex]
theorem q11EdgeS001G002082P06AtanRatio_exact : (q11EdgeS001G002082P06AtanReduced - (q11EdgeS001G002082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082P06AtanReduced * ((q11EdgeS001G002082P06AtanIndex : Rat) / 4)) = q11EdgeS001G002082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G002082P06AtanReduced = N3.frac (93342237725000000000) (1756471206590308243209) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1756471206590308243209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1756471206590308243209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93342237725000000000 : Int) * 1 - (0 : Int) * 1756471206590308243209) * (1756471206590308243209 : Int) = (93342237725000000000 : Int) * 1756471206590308243209 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082P06AtanReduced - ((q11EdgeS001G002082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (93342237725000000000) (1756471206590308243209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1756471206590308243209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93342237725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1756471206590308243209 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082P06AtanReduced * ((q11EdgeS001G002082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082P06AtanReduced * ((q11EdgeS001G002082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1756471206590308243209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1756471206590308243209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (93342237725000000000 : Int) * 1 * (1756471206590308243209 : Int) = (93342237725000000000 : Int) * 1756471206590308243209 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P06AtanReduced - ((q11EdgeS001G002082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P06AtanReduced * ((q11EdgeS001G002082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (93342237725000000000) (1756471206590308243209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082P06AtanRatio = N3.frac (93342237725000000000) (1756471206590308243209) := rfl
  have hInt35 : (1756471206590308243209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1756471206590308243209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (93342237725000000000 : Int) * 1756471206590308243209 = (93342237725000000000 : Int) * 1756471206590308243209 := rfl
  have hBridge38 : ((q11EdgeS001G002082P06AtanReduced - ((q11EdgeS001G002082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P06AtanReduced * ((q11EdgeS001G002082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082P06AtanDown_exact : rdn q11EdgeS001G002082P06AtanRatio = q11EdgeS001G002082P06AtanDown := by
  have hBridge1 : q11EdgeS001G002082P06AtanRatio = N3.frac (93342237725000000000) (1756471206590308243209) := rfl
  have hInt2 : 0 < (1756471206590308243209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58430149811 : Int) * 1756471206590308243209 ≤ (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1489463898229906616501 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 < ((58430149811 : Int)+1) * 1756471206590308243209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267007308360401626707 rfl
  have hBridge5 : (rdn q11EdgeS001G002082P06AtanRatio) = N3.frac (58430149811) 1099511627776 := root129_rdn_cert (58430149811 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58430149811 : Int) * 1099511627776 = (58430149811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082P06AtanRatio) = q11EdgeS001G002082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082P06AtanUp_exact : rup q11EdgeS001G002082P06AtanRatio = q11EdgeS001G002082P06AtanUp := by
  have hBridge1 : q11EdgeS001G002082P06AtanRatio = N3.frac (93342237725000000000) (1756471206590308243209) := rfl
  have hInt2 : 0 < (1756471206590308243209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58430149812 : Int)-1) * 1756471206590308243209 < (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1489463898229906616500 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 ≤ (58430149812 : Int) * 1756471206590308243209 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267007308360401626708 rfl
  have hBridge5 : (rup q11EdgeS001G002082P06AtanRatio) = N3.frac (58430149812) 1099511627776 := root129_rup_cert (58430149812 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P06AtanUp = N3.frac (14607537453) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58430149812 : Int) * 274877906944 = (14607537453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082P06AtanRatio) = q11EdgeS001G002082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082P06AtanH0 : Rat := ((812644300671720352767372153006507105032093999142850003791336776135022654381217809208920554496433507554537902502980431954343 : Rat) / (315 * 2 ^ 400))
def q11EdgeS001G002082P06AtanH1 : Rat := ((223899377502695463634851134684932251545200594017927304175174128245490298498141899823309884759963057 : Rat) / (315 * 2 ^ 320))
def q11EdgeS001G002082P06AtanH2 : Rat := ((111087321216852907487488926754213262086112163996731447328909557359590587063 : Rat) / (315 * 2 ^ 240))
def q11EdgeS001G002082P06AtanH3 : Rat := ((13124689886228134063070584204784287637002770201965 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G002082P06AtanH4 : Rat := ((1206132479463499799249677 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G002082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P06AtanP1 : Rat := ((3414082406935903335721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G002082P06AtanP2 : Rat := ((11655958681349251061279469903265694834589841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G002082P06AtanP3 : Rat := ((39794403469966289000491978623002485942819245371476917524759010361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G002082P06AtanP4 : Rat := ((135861372781320971640259776675900847955012958555316221766514043563238568969510700405281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G002082P06AtanP5 : Rat := ((463841922594868326697508437657574215013648938019461359755151413130433427288250918190694517640591554504342601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G002082P06AtanP6 : Rat := ((1583594547530465022668402788076239726660626768545219634573361973245162778621297353769792047323712334707002839122693029056105350321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G002082P06AtanH6_exact : hsum (-q11EdgeS001G002082P06AtanDown ^ 2) 6 0 = q11EdgeS001G002082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge8 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (-3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082P06AtanH5_exact : hsum (-q11EdgeS001G002082P06AtanDown ^ 2) 5 1 = q11EdgeS001G002082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge8 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (-3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3414082406935903335721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH6)) = q11EdgeS001G002082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P06AtanDown ^ 2) 5 0 q11EdgeS001G002082P06AtanH6 q11EdgeS001G002082P06AtanH5 q11EdgeS001G002082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_875b83a600e99261 : q11EdgeS001G002082P06AtanH4 = N3.frac (1206132479463499799249677) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanH4_exact : hsum (-q11EdgeS001G002082P06AtanDown ^ 2) 4 2 = q11EdgeS001G002082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge8 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (-3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P06AtanH4 = N3.frac (1206132479463499799249677) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_875b83a600e99261
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3414082406935903335721 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-310371127903263939611 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH5) = N3.frac (-310371127903263939611) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-310371127903263939611 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206132479463499799249677 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH5)) = N3.frac (1206132479463499799249677) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206132479463499799249677 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206132479463499799249677 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH5)) = q11EdgeS001G002082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P06AtanDown ^ 2) 4 1 q11EdgeS001G002082P06AtanH5 q11EdgeS001G002082P06AtanH4 q11EdgeS001G002082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_993455cbe483e183 : q11EdgeS001G002082P06AtanH3 = N3.frac (13124689886228134063070584204784287637002770201965) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanH3_exact : hsum (-q11EdgeS001G002082P06AtanDown ^ 2) 3 3 = q11EdgeS001G002082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge8 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (-3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P06AtanH3 = N3.frac (13124689886228134063070584204784287637002770201965) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_993455cbe483e183
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P06AtanH4 = N3.frac (1206132479463499799249677) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_875b83a600e99261
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3414082406935903335721 : Int) * (1206132479463499799249677 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-4117835678570314394654184237465648557231812117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH4) = N3.frac (-4117835678570314394654184237465648557231812117) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-4117835678570314394654184237465648557231812117 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13124689886228134063070584204784287637002770201965 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH4)) = N3.frac (13124689886228134063070584204784287637002770201965) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13124689886228134063070584204784287637002770201965 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13124689886228134063070584204784287637002770201965 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH4)) = q11EdgeS001G002082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P06AtanDown ^ 2) 3 2 q11EdgeS001G002082P06AtanH4 q11EdgeS001G002082P06AtanH3 q11EdgeS001G002082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_147447b9ca3071d4 : q11EdgeS001G002082P06AtanH2 = N3.frac (111087321216852907487488926754213262086112163996731447328909557359590587063) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanH2_exact : hsum (-q11EdgeS001G002082P06AtanDown ^ 2) 2 4 = q11EdgeS001G002082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge8 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (-3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P06AtanH2 = N3.frac (111087321216852907487488926754213262086112163996731447328909557359590587063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_147447b9ca3071d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P06AtanH3 = N3.frac (13124689886228134063070584204784287637002770201965) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_993455cbe483e183
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3414082406935903335721 : Int) * (13124689886228134063070584204784287637002770201965 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-44808772837061055251763158518120882203864301286509406550326664368891765 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH3) = N3.frac (-44808772837061055251763158518120882203864301286509406550326664368891765) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-44808772837061055251763158518120882203864301286509406550326664368891765 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111087321216852907487488926754213262086112163996731447328909557359590587063 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH3)) = N3.frac (111087321216852907487488926754213262086112163996731447328909557359590587063) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111087321216852907487488926754213262086112163996731447328909557359590587063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111087321216852907487488926754213262086112163996731447328909557359590587063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH3)) = q11EdgeS001G002082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P06AtanDown ^ 2) 2 3 q11EdgeS001G002082P06AtanH3 q11EdgeS001G002082P06AtanH2 q11EdgeS001G002082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dff4c17ada9a4b45 : q11EdgeS001G002082P06AtanH1 = N3.frac (223899377502695463634851134684932251545200594017927304175174128245490298498141899823309884759963057) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanH1_exact : hsum (-q11EdgeS001G002082P06AtanDown ^ 2) 1 5 = q11EdgeS001G002082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge8 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (-3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P06AtanH1 = N3.frac (223899377502695463634851134684932251545200594017927304175174128245490298498141899823309884759963057) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dff4c17ada9a4b45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P06AtanH2 = N3.frac (111087321216852907487488926754213262086112163996731447328909557359590587063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_147447b9ca3071d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3414082406935903335721 : Int) * (111087321216852907487488926754213262086112163996731447328909557359590587063 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-379261269000095016626144462870720488083380829521236669265240575842772708825357929101134368377423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH2) = N3.frac (-379261269000095016626144462870720488083380829521236669265240575842772708825357929101134368377423) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-379261269000095016626144462870720488083380829521236669265240575842772708825357929101134368377423 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223899377502695463634851134684932251545200594017927304175174128245490298498141899823309884759963057 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH2)) = N3.frac (223899377502695463634851134684932251545200594017927304175174128245490298498141899823309884759963057) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223899377502695463634851134684932251545200594017927304175174128245490298498141899823309884759963057 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223899377502695463634851134684932251545200594017927304175174128245490298498141899823309884759963057 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH2)) = q11EdgeS001G002082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P06AtanDown ^ 2) 1 4 q11EdgeS001G002082P06AtanH2 q11EdgeS001G002082P06AtanH1 q11EdgeS001G002082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_df4c8595cb2d1154 : q11EdgeS001G002082P06AtanH0 = N3.frac (812644300671720352767372153006507105032093999142850003791336776135022654381217809208920554496433507554537902502980431954343) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanH0_exact : hsum (-q11EdgeS001G002082P06AtanDown ^ 2) 0 6 = q11EdgeS001G002082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge8 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (-3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P06AtanH0 = N3.frac (812644300671720352767372153006507105032093999142850003791336776135022654381217809208920554496433507554537902502980431954343) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df4c8595cb2d1154
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P06AtanH1 = N3.frac (223899377502695463634851134684932251545200594017927304175174128245490298498141899823309884759963057) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dff4c17ada9a4b45
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3414082406935903335721 : Int) * (223899377502695463634851134684932251545200594017927304175174128245490298498141899823309884759963057 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-764410925655852974242386174441635381763325598355402750320921175281346554087167099417731786809909347771596668435028459097 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH1) = N3.frac (-764410925655852974242386174441635381763325598355402750320921175281346554087167099417731786809909347771596668435028459097) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-764410925655852974242386174441635381763325598355402750320921175281346554087167099417731786809909347771596668435028459097 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812644300671720352767372153006507105032093999142850003791336776135022654381217809208920554496433507554537902502980431954343 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH1)) = N3.frac (812644300671720352767372153006507105032093999142850003791336776135022654381217809208920554496433507554537902502980431954343) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812644300671720352767372153006507105032093999142850003791336776135022654381217809208920554496433507554537902502980431954343 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812644300671720352767372153006507105032093999142850003791336776135022654381217809208920554496433507554537902502980431954343 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P06AtanDown ^ 2)) * q11EdgeS001G002082P06AtanH1)) = q11EdgeS001G002082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P06AtanDown ^ 2) 0 5 q11EdgeS001G002082P06AtanH1 q11EdgeS001G002082P06AtanH0 q11EdgeS001G002082P06AtanH1_exact hBridge33
theorem q11EdgeS001G002082P06AtanP0_exact : (q11EdgeS001G002082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G002082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bef1bad48e093601 : q11EdgeS001G002082P06AtanP1 = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanP1_exact : (q11EdgeS001G002082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G002082P06AtanP1 = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bef1bad48e093601
  have hBridge2 : q11EdgeS001G002082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge10 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3414082406935903335721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P06AtanP0 * (q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3414082406935903335721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3414082406935903335721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P06AtanP0 * (q11EdgeS001G002082P06AtanDown ^ 2)) = q11EdgeS001G002082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P06AtanDown ^ 2) 0 q11EdgeS001G002082P06AtanP0 q11EdgeS001G002082P06AtanP1 q11EdgeS001G002082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_da3e75712b0108ba : q11EdgeS001G002082P06AtanP2 = N3.frac (11655958681349251061279469903265694834589841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanP2_exact : (q11EdgeS001G002082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G002082P06AtanP2 = N3.frac (11655958681349251061279469903265694834589841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da3e75712b0108ba
  have hBridge2 : q11EdgeS001G002082P06AtanP1 = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bef1bad48e093601
  have hBridge3 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge10 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3414082406935903335721 : Int) * (3414082406935903335721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11655958681349251061279469903265694834589841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P06AtanP1 * (q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (11655958681349251061279469903265694834589841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11655958681349251061279469903265694834589841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11655958681349251061279469903265694834589841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P06AtanP1 * (q11EdgeS001G002082P06AtanDown ^ 2)) = q11EdgeS001G002082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P06AtanDown ^ 2) 1 q11EdgeS001G002082P06AtanP1 q11EdgeS001G002082P06AtanP2 q11EdgeS001G002082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_201b14bb248e8a93 : q11EdgeS001G002082P06AtanP3 = N3.frac (39794403469966289000491978623002485942819245371476917524759010361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanP3_exact : (q11EdgeS001G002082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G002082P06AtanP3 = N3.frac (39794403469966289000491978623002485942819245371476917524759010361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_201b14bb248e8a93
  have hBridge2 : q11EdgeS001G002082P06AtanP2 = N3.frac (11655958681349251061279469903265694834589841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da3e75712b0108ba
  have hBridge3 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge10 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11655958681349251061279469903265694834589841 : Int) * (3414082406935903335721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (39794403469966289000491978623002485942819245371476917524759010361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P06AtanP2 * (q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (39794403469966289000491978623002485942819245371476917524759010361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39794403469966289000491978623002485942819245371476917524759010361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (39794403469966289000491978623002485942819245371476917524759010361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P06AtanP2 * (q11EdgeS001G002082P06AtanDown ^ 2)) = q11EdgeS001G002082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P06AtanDown ^ 2) 2 q11EdgeS001G002082P06AtanP2 q11EdgeS001G002082P06AtanP3 q11EdgeS001G002082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_33ce2ec4724b457c : q11EdgeS001G002082P06AtanP4 = N3.frac (135861372781320971640259776675900847955012958555316221766514043563238568969510700405281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanP4_exact : (q11EdgeS001G002082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G002082P06AtanP4 = N3.frac (135861372781320971640259776675900847955012958555316221766514043563238568969510700405281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33ce2ec4724b457c
  have hBridge2 : q11EdgeS001G002082P06AtanP3 = N3.frac (39794403469966289000491978623002485942819245371476917524759010361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_201b14bb248e8a93
  have hBridge3 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge10 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39794403469966289000491978623002485942819245371476917524759010361 : Int) * (3414082406935903335721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (135861372781320971640259776675900847955012958555316221766514043563238568969510700405281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P06AtanP3 * (q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (135861372781320971640259776675900847955012958555316221766514043563238568969510700405281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135861372781320971640259776675900847955012958555316221766514043563238568969510700405281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (135861372781320971640259776675900847955012958555316221766514043563238568969510700405281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P06AtanP3 * (q11EdgeS001G002082P06AtanDown ^ 2)) = q11EdgeS001G002082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P06AtanDown ^ 2) 3 q11EdgeS001G002082P06AtanP3 q11EdgeS001G002082P06AtanP4 q11EdgeS001G002082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_44773c0b90b84ac3 : q11EdgeS001G002082P06AtanP5 = N3.frac (463841922594868326697508437657574215013648938019461359755151413130433427288250918190694517640591554504342601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanP5_exact : (q11EdgeS001G002082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G002082P06AtanP5 = N3.frac (463841922594868326697508437657574215013648938019461359755151413130433427288250918190694517640591554504342601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44773c0b90b84ac3
  have hBridge2 : q11EdgeS001G002082P06AtanP4 = N3.frac (135861372781320971640259776675900847955012958555316221766514043563238568969510700405281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33ce2ec4724b457c
  have hBridge3 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge10 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135861372781320971640259776675900847955012958555316221766514043563238568969510700405281 : Int) * (3414082406935903335721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (463841922594868326697508437657574215013648938019461359755151413130433427288250918190694517640591554504342601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P06AtanP4 * (q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (463841922594868326697508437657574215013648938019461359755151413130433427288250918190694517640591554504342601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (463841922594868326697508437657574215013648938019461359755151413130433427288250918190694517640591554504342601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (463841922594868326697508437657574215013648938019461359755151413130433427288250918190694517640591554504342601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P06AtanP4 * (q11EdgeS001G002082P06AtanDown ^ 2)) = q11EdgeS001G002082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P06AtanDown ^ 2) 4 q11EdgeS001G002082P06AtanP4 q11EdgeS001G002082P06AtanP5 q11EdgeS001G002082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d6cc49ebe841b186 : q11EdgeS001G002082P06AtanP6 = N3.frac (1583594547530465022668402788076239726660626768545219634573361973245162778621297353769792047323712334707002839122693029056105350321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanP6_exact : (q11EdgeS001G002082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G002082P06AtanP6 = N3.frac (1583594547530465022668402788076239726660626768545219634573361973245162778621297353769792047323712334707002839122693029056105350321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d6cc49ebe841b186
  have hBridge2 : q11EdgeS001G002082P06AtanP5 = N3.frac (463841922594868326697508437657574215013648938019461359755151413130433427288250918190694517640591554504342601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44773c0b90b84ac3
  have hBridge3 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58430149811 : Int) * (58430149811 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3414082406935903335721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P06AtanDown ^ 2) = (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanDown) := pow_two q11EdgeS001G002082P06AtanDown
  have hBridge10 : (q11EdgeS001G002082P06AtanDown ^ 2) = N3.frac (3414082406935903335721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (463841922594868326697508437657574215013648938019461359755151413130433427288250918190694517640591554504342601 : Int) * (3414082406935903335721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1583594547530465022668402788076239726660626768545219634573361973245162778621297353769792047323712334707002839122693029056105350321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P06AtanP5 * (q11EdgeS001G002082P06AtanDown ^ 2)) = N3.frac (1583594547530465022668402788076239726660626768545219634573361973245162778621297353769792047323712334707002839122693029056105350321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1583594547530465022668402788076239726660626768545219634573361973245162778621297353769792047323712334707002839122693029056105350321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1583594547530465022668402788076239726660626768545219634573361973245162778621297353769792047323712334707002839122693029056105350321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P06AtanP5 * (q11EdgeS001G002082P06AtanDown ^ 2)) = q11EdgeS001G002082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P06AtanDown ^ 2) 5 q11EdgeS001G002082P06AtanP5 q11EdgeS001G002082P06AtanP6 q11EdgeS001G002082P06AtanP5_exact hBridge19
def q11EdgeS001G002082P06AtanSeries : QI := ⟨((746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559 : Rat) / (4095 * 2 ^ 520)), ((746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS001G002082P06AtanShifted : QI := ⟨((746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559 : Rat) / (4095 * 2 ^ 520)), ((746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS001G002082P06AtanPositive : QI := ⟨((406882409179912362520326706552710257047390410987645675712386139256435612738272717489840216198604734469509518874224010821495387593082750694502402649215628170675952966743031187 : Rat) / (78105926513671875 * 2 ^ 520)), ((406882409180156190696396201659377365870205549460871125369902237102238091066425894215618852743522576941054606893613097162146616688077047878075877423708207233906109419201036909 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS001G002082P06AtanValue : QI := ⟨((208591698353 : Rat) / 137438953472), ((834366793413 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fe7eb6b7800c3137 : q11EdgeS001G002082P06AtanSeries.lo = N3.frac (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09ed12c738b0a067 : q11EdgeS001G002082P06AtanSeries.hi = N3.frac (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanSeries_exact : atser q11EdgeS001G002082P06AtanRatio = q11EdgeS001G002082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082P06AtanRatio q11EdgeS001G002082P06AtanDown q11EdgeS001G002082P06AtanUp q11EdgeS001G002082P06AtanH0 q11EdgeS001G002082P06AtanP6 q11EdgeS001G002082P06AtanSeries
    q11EdgeS001G002082P06AtanDown_exact q11EdgeS001G002082P06AtanUp_exact q11EdgeS001G002082P06AtanH0_exact q11EdgeS001G002082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P06AtanDown = N3.frac (58430149811) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082P06AtanUp = N3.frac (14607537453) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G002082P06AtanH0 = N3.frac (812644300671720352767372153006507105032093999142850003791336776135022654381217809208920554496433507554537902502980431954343) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df4c8595cb2d1154
  have hBridge7 : q11EdgeS001G002082P06AtanP6 = N3.frac (1583594547530465022668402788076239726660626768545219634573361973245162778621297353769792047323712334707002839122693029056105350321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d6cc49ebe841b186
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (58430149811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58430149811 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (58430149811 : Int) * (812644300671720352767372153006507105032093999142850003791336776135022654381217809208920554496433507554537902502980431954343 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (47482928231303948143295323332959824204861164332950831311029725813523143259373432096698443396823799511611849896126858513093753002079173 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanH0) = N3.frac (47482928231303948143295323332959824204861164332950831311029725813523143259373432096698443396823799511611849896126858513093753002079173) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58430149811 : Int) * (1583594547530465022668402788076239726660626768545219634573361973245162778621297353769792047323712334707002839122693029056105350321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (92529666652087831361010285883384771718330112841254005776020215166645434985923432415946814931440913329598750680741285497513611543454666939331 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanP6) = N3.frac (92529666652087831361010285883384771718330112841254005776020215166645434985923432415946814931440913329598750680741285497513611543454666939331) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (92529666652087831361010285883384771718330112841254005776020215166645434985923432415946814931440913329598750680741285497513611543454666939331 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (92529666652087831361010285883384771718330112841254005776020215166645434985923432415946814931440913329598750680741285497513611543454666939331 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanP6) / (13 : Rat)) = N3.frac (92529666652087831361010285883384771718330112841254005776020215166645434985923432415946814931440913329598750680741285497513611543454666939331) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((47482928231303948143295323332959824204861164332950831311029725813523143259373432096698443396823799511611849896126858513093753002079173 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (92529666652087831361010285883384771718330112841254005776020215166645434985923432415946814931440913329598750680741285497513611543454666939331 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanH0) - ((q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanP6) / (13 : Rat))) = N3.frac (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((47482928231303948143295323332959824204861164332950831311029725813523143259373432096698443396823799511611849896126858513093753002079173 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (92529666652087831361010285883384771718330112841254005776020215166645434985923432415946814931440913329598750680741285497513611543454666939331 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (746243393086512648347419862876836882269808188299321726328726744355844121905597561167036142038887698018837645859298150453859108138938986085483241734881818831089 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanH0) + ((q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanP6) / (13 : Rat))) = N3.frac (746243393086512648347419862876836882269808188299321726328726744355844121905597561167036142038887698018837645859298150453859108138938986085483241734881818831089) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14607537453 : Int) * 1099511627776 - (58430149811 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G002082P06AtanUp - q11EdgeS001G002082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((746243393086512648347419862876836882269808188299321726328726744355844121905597561167036142038887698018837645859298150453859108138938986085483241734881818831089 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanH0) + ((q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P06AtanUp - q11EdgeS001G002082P06AtanDown)) = N3.frac (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082P06AtanSeries.lo = N3.frac (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe7eb6b7800c3137
  have hBridge52 : q11EdgeS001G002082P06AtanSeries.hi = N3.frac (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09ed12c738b0a067
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanH0) - ((q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanP6) / (13 : Rat))) = q11EdgeS001G002082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanH0) + ((q11EdgeS001G002082P06AtanDown * q11EdgeS001G002082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P06AtanUp - q11EdgeS001G002082P06AtanDown)) = q11EdgeS001G002082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cca2521e3c67cd45 : q11EdgeS001G002082P06AtanShifted.lo = N3.frac (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65c622ea2e07dfc5 : q11EdgeS001G002082P06AtanShifted.hi = N3.frac (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanShifted_exact : atanS q11EdgeS001G002082P06AtanReduced = q11EdgeS001G002082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082P06AtanReduced q11EdgeS001G002082P06AtanRatio q11EdgeS001G002082P06AtanIndex q11EdgeS001G002082P06AtanSeries q11EdgeS001G002082P06AtanShifted
    q11EdgeS001G002082P06AtanIndex_exact q11EdgeS001G002082P06AtanRatio_exact q11EdgeS001G002082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P06AtanSeries.lo = N3.frac (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe7eb6b7800c3137
  have hBridge5 : q11EdgeS001G002082P06AtanSeries.hi = N3.frac (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09ed12c738b0a067
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082P06AtanSeries.lo) = N3.frac (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082P06AtanSeries.hi) = N3.frac (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082P06AtanShifted.lo = N3.frac (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cca2521e3c67cd45
  have hBridge17 : q11EdgeS001G002082P06AtanShifted.hi = N3.frac (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65c622ea2e07dfc5
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082P06AtanSeries.lo) = q11EdgeS001G002082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082P06AtanSeries.hi) = q11EdgeS001G002082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_54e991b57beeb741 : q11EdgeS001G002082P06AtanPositive.lo = N3.frac (406882409179912362520326706552710257047390410987645675712386139256435612738272717489840216198604734469509518874224010821495387593082750694502402649215628170675952966743031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_623e60655d59b0d1 : q11EdgeS001G002082P06AtanPositive.hi = N3.frac (406882409180156190696396201659377365870205549460871125369902237102238091066425894215618852743522576941054606893613097162146616688077047878075877423708207233906109419201036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P06AtanPositive_exact : atanP q11EdgeS001G002082P06AtanMagnitude = q11EdgeS001G002082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082P06AtanMagnitude q11EdgeS001G002082P06AtanReduced q11EdgeS001G002082P06AtanShifted q11EdgeS001G002082P06AtanPositive
    q11EdgeS001G002082P06AtanReduced_exact q11EdgeS001G002082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P06AtanMagnitude = N3.frac (1756471206590308243209) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (1 : Int) * 93342237725000000000 < (1756471206590308243209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1663128968865308243208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082P06AtanShifted.lo = N3.frac (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cca2521e3c67cd45
  have hBridge24 : q11EdgeS001G002082P06AtanShifted.hi = N3.frac (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65c622ea2e07dfc5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (746243393099296208660963851064344522925811204321362235722939801218612369655263458437503082253280351510882645481197641736801268259695845545889927263211077101809 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (406882409179912362520326706552710257047390410987645675712386139256435612738272717489840216198604734469509518874224010821495387593082750694502402649215628170675952966743031187 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P06AtanShifted.hi) = N3.frac (406882409179912362520326706552710257047390410987645675712386139256435612738272717489840216198604734469509518874224010821495387593082750694502402649215628170675952966743031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (746243393086512590053729872061503124833328081766915543780755654365820483012862006180412100907125275972344239051522752806646179271929122651907969358441647052559 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (406882409180156190696396201659377365870205549460871125369902237102238091066425894215618852743522576941054606893613097162146616688077047878075877423708207233906109419201036909 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P06AtanShifted.lo) = N3.frac (406882409180156190696396201659377365870205549460871125369902237102238091066425894215618852743522576941054606893613097162146616688077047878075877423708207233906109419201036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082P06AtanPositive.lo = N3.frac (406882409179912362520326706552710257047390410987645675712386139256435612738272717489840216198604734469509518874224010821495387593082750694502402649215628170675952966743031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54e991b57beeb741
  have hBridge46 : q11EdgeS001G002082P06AtanPositive.hi = N3.frac (406882409180156190696396201659377365870205549460871125369902237102238091066425894215618852743522576941054606893613097162146616688077047878075877423708207233906109419201036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_623e60655d59b0d1
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (406882409179912362520326706552710257047390410987645675712386139256435612738272717489840216198604734469509518874224010821495387593082750694502402649215628170675952966743031187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (406882409179912362520326706552710257047390410987645675712386139256435612738272717489840216198604734469509518874224010821495387593082750694502402649215628170675952966743031187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P06AtanShifted.hi) = q11EdgeS001G002082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (406882409180156190696396201659377365870205549460871125369902237102238091066425894215618852743522576941054606893613097162146616688077047878075877423708207233906109419201036909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (406882409180156190696396201659377365870205549460871125369902237102238091066425894215618852743522576941054606893613097162146616688077047878075877423708207233906109419201036909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P06AtanShifted.lo) = q11EdgeS001G002082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082P06AtanValue_exact : atanI q11EdgeS001G002082P06AtanArgument = q11EdgeS001G002082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082P06AtanArgument q11EdgeS001G002082P06AtanMagnitude q11EdgeS001G002082P06AtanPositive q11EdgeS001G002082P06AtanValue
    q11EdgeS001G002082P06AtanMagnitude_exact q11EdgeS001G002082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P06AtanArgument = N3.frac (1756471206590308243209) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (0 : Int) * 93342237725000000000 ≤ (1756471206590308243209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756471206590308243209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P06AtanPositive.lo = N3.frac (406882409179912362520326706552710257047390410987645675712386139256435612738272717489840216198604734469509518874224010821495387593082750694502402649215628170675952966743031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54e991b57beeb741
  have hBridge10 : q11EdgeS001G002082P06AtanPositive.hi = N3.frac (406882409180156190696396201659377365870205549460871125369902237102238091066425894215618852743522576941054606893613097162146616688077047878075877423708207233906109419201036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_623e60655d59b0d1
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1668733586824 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (406882409179912362520326706552710257047390410987645675712386139256435612738272717489840216198604734469509518874224010821495387593082750694502402649215628170675952966743031187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 222126079773360190141429624122856413716405767715130886122315518653114853999551793870913828321152300176868901218215601354128525594584937464187778319366811083646613522703450112 rfl
  have hInt13 : (406882409179912362520326706552710257047390410987645675712386139256435612738272717489840216198604734469509518874224010821495387593082750694502402649215628170675952966743031187 : Int) * 1099511627776 < ((1668733586824 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45964611013333829012650612047323956850137215855796120136366044393958503925991052174025992240339250293788718211831568461526367716523076226879828090203083316353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS001G002082P06AtanPositive.lo) = N3.frac (1668733586824) 1099511627776 := root129_rdn_cert (1668733586824 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1668733586826 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (406882409180156190696396201659377365870205549460871125369902237102238091066425894215618852743522576941054606893613097162146616688077047878075877423708207233906109419201036909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 222127303754489865417368959885880112580820330109270335225603951168703925700275596374471523834147439681901453287008573670744662031440461571930302154363466256898041201645584383 rfl
  have hInt17 : (406882409180156190696396201659377365870205549460871125369902237102238091066425894215618852743522576941054606893613097162146616688077047878075877423708207233906109419201036909 : Int) * 1099511627776 ≤ (1668733586826 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45963387032204153736711276284300257985722653461656671033077611878369432225267249670468296727344110788756166143038596144910231279667552119137304255206428143101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS001G002082P06AtanPositive.hi) = N3.frac (1668733586826) 1099511627776 := root129_rup_cert (1668733586826 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082P06AtanValue.lo = N3.frac (208591698353) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G002082P06AtanValue.hi = N3.frac (834366793413) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668733586824 : Int) * 137438953472 = (208591698353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082P06AtanPositive.lo) = q11EdgeS001G002082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668733586826 : Int) * 549755813888 = (834366793413 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082P06AtanPositive.hi) = q11EdgeS001G002082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082P06 : EV := ⟨⟨((-893356188365 : Rat) / 1099511627776), ((-446678094181 : Rat) / 549755813888)⟩, ⟨((374395288743 : Rat) / 1099511627776), ((46799411093 : Rat) / 137438953472)⟩, ⟨((208591698353 : Rat) / 137438953472), ((834366793413 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G002082P06AtU_exact : edge q11EdgeS001G002082P06U q11EdgeS001G002082Y = q11EdgeS001G002082P06 := by
  refine q11Edge082_exact q11EdgeS001G002082P06U q11EdgeS001G002082Y q11EdgeS001G002082P06LogArgument q11EdgeS001G002082P06AtanArgument q11EdgeS001G002082P06LogValue q11EdgeS001G002082P06AtanValue q11EdgeS001G002082P06
    q11EdgeS001G002082P06LogArgument_exact q11EdgeS001G002082P06AtanArgument_exact q11EdgeS001G002082P06LogValue_exact q11EdgeS001G002082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P06U = N3.frac (1756471206590308243209) (1251329154416355205000) := rfl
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
  have hInt18 : (0 : Int) * 1251329154416355205000 ≤ (1756471206590308243209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756471206590308243209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082P06LogValue.lo = N3.frac (374395288743) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G002082P06LogValue.hi = N3.frac (46799411093) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374395288743 : Int) * (1099511627776 : Int) = (374395288743 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.lo) = N3.frac (374395288743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (46799411093 : Int) * (137438953472 : Int) = (46799411093 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.hi) = N3.frac (46799411093) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082P06AtanValue.lo = N3.frac (208591698353) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G002082P06AtanValue.hi = N3.frac (834366793413) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374395288743 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-725116339033 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.lo) - (1 : Rat)) = N3.frac (-725116339033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1756471206590308243209 : Int) * (-725116339033 : Int) * (1375850955455892370686560174080000 : Int) = (-1273645970939640536014711863876897 : Int) * 1251329154416355205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1273645970939640536014711863876897) (1375850955455892370686560174080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537441779474957957299437568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (208591698353 : Int) * (537441779474957957299437568 : Int) = (60845049672272553021640625 : Int) * 250265830883271041 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082P06AtanValue.lo) = N3.frac (60845049672272553021640625) (537441779474957957299437568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537441779474957957299437568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1273645970939640536014711863876897 : Int) * 537441779474957957299437568 + (60845049672272553021640625 : Int) * 1375850955455892370686560174080000) * (1375850955455892370686560174080000 : Int) = (-1117882643778622800279311863876897 : Int) * 1375850955455892370686560174080000 * 537441779474957957299437568 := rfl
  have hBridge57 : ((q11EdgeS001G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P06AtanValue.lo)) = N3.frac (-1117882643778622800279311863876897) (1375850955455892370686560174080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((46799411093 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-90639542379 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.hi) - (1 : Rat)) = N3.frac (-90639542379) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171981369431986546335820021760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1756471206590308243209 : Int) * (-90639542379 : Int) * (171981369431986546335820021760000 : Int) = (-159205746367235508101015194454211 : Int) * 1251329154416355205000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.hi) - (1 : Rat))) = N3.frac (-159205746367235508101015194454211) (171981369431986546335820021760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149767117899831829197750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (834366793413 : Int) * (2149767117899831829197750272 : Int) = (243380198689381906579453125 : Int) * 250265830883271041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082P06AtanValue.hi) = N3.frac (243380198689381906579453125) (2149767117899831829197750272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171981369431986546335820021760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149767117899831829197750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171981369431986546335820021760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-159205746367235508101015194454211 : Int) * 2149767117899831829197750272 + (243380198689381906579453125 : Int) * 171981369431986546335820021760000) * (171981369431986546335820021760000 : Int) = (-139735330472084955574658944454211 : Int) * 171981369431986546335820021760000 * 2149767117899831829197750272 := rfl
  have hBridge77 : ((q11EdgeS001G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P06AtanValue.hi)) = N3.frac (-139735330472084955574658944454211) (171981369431986546335820021760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375850955455892370686560174080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-893356188365 : Int) * 1375850955455892370686560174080000 ≤ (-1117882643778622800279311863876897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 847494629615520340884116029308928 rfl
  have hInt80 : (-1117882643778622800279311863876897 : Int) * 1099511627776 < ((-893356188365 : Int)+1) * 1375850955455892370686560174080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528356325840372029802444144771071 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P06AtanValue.lo))) = N3.frac (-893356188365) 1099511627776 := root129_rdn_cert (-893356188365 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171981369431986546335820021760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-893356188362 : Int)-1) * 171981369431986546335820021760000 < (-139735330472084955574658944454211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29039373210757300605814271115263 rfl
  have hInt84 : (-139735330472084955574658944454211 : Int) * 1099511627776 ≤ (-893356188362 : Int) * 171981369431986546335820021760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142941996221229245730005750644736 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P06AtanValue.hi))) = N3.frac (-893356188362) 1099511627776 := root129_rup_cert (-893356188362 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082P06.g.lo = N3.frac (-893356188365) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-893356188365 : Int) * 1099511627776 = (-893356188365 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P06AtanValue.lo))) = q11EdgeS001G002082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082P06.g.hi = N3.frac (-446678094181) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-893356188362 : Int) * 549755813888 = (-446678094181 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P06AtanValue.hi))) = q11EdgeS001G002082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082P06.l.lo = N3.frac (374395288743) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374395288743 : Int) * 1099511627776 = (374395288743 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.lo) = q11EdgeS001G002082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082P06.l.hi = N3.frac (46799411093) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (46799411093 : Int) * 137438953472 = (46799411093 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P06LogValue.hi) = q11EdgeS001G002082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082P06.a.lo = N3.frac (208591698353) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (208591698353 : Int) * 137438953472 = (208591698353 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G002082P06AtanValue.lo = q11EdgeS001G002082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082P06.a.hi = N3.frac (834366793413) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834366793413 : Int) * 549755813888 = (834366793413 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G002082P06AtanValue.hi = q11EdgeS001G002082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082P06_exact : edge (q11EdgeS001G002082X - pinnedEdge 6) q11EdgeS001G002082Y = q11EdgeS001G002082P06 := by
  rw [q11EdgeS001G002082P06U_exact]
  exact q11EdgeS001G002082P06AtU_exact

end Li2Lean.P0.Q11Data
end
