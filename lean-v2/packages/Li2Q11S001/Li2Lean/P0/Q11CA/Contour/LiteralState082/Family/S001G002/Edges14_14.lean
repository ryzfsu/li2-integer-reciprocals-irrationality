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
def q11EdgeS001G002082E0U : Rat := ((3007800361006663448209 : Rat) / 1251329154416355205000)
def q11EdgeS001G002082E0LogArgument : Rat := ((9055575785015325378032739408440034025307681 : Rat) / 1565824652692350529045644796730592025000000)
def q11EdgeS001G002082E0AtanArgument : Rat := ((3007800361006663448209 : Rat) / 93342237725000000000)
theorem q11EdgeS001G002082E0U_exact : q11EdgeS001G002082X = q11EdgeS001G002082E0U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082E0U = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007800361006663448209 : Int) * 1251329154416355205000 = (3007800361006663448209 : Int) * 1251329154416355205000 := rfl
  have hBridge6 : q11EdgeS001G002082X = q11EdgeS001G002082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G002082E0LogArgument_exact : q11EdgeS001G002082E0U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082E0LogArgument := by
  have hBridge1 : q11EdgeS001G002082E0U = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hInt2 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007800361006663448209 : Int) * (3007800361006663448209 : Int) * (1565824652692350529045644796730592025000000 : Int) = (9046863011671814964857114408440034025307681 : Int) * 1251329154416355205000 * 1251329154416355205000 := rfl
  have hBridge6 : (q11EdgeS001G002082E0U * q11EdgeS001G002082E0U) = N3.frac (9046863011671814964857114408440034025307681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0U ^ 2) = (q11EdgeS001G002082E0U * q11EdgeS001G002082E0U) := pow_two q11EdgeS001G002082E0U
  have hBridge8 : (q11EdgeS001G002082E0U ^ 2) = N3.frac (9046863011671814964857114408440034025307681) (1565824652692350529045644796730592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9046863011671814964857114408440034025307681 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 1565824652692350529045644796730592025000000) * (1565824652692350529045644796730592025000000 : Int) = (9055575785015325378032739408440034025307681 : Int) * 1565824652692350529045644796730592025000000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082E0U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (9055575785015325378032739408440034025307681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082E0LogArgument = N3.frac (9055575785015325378032739408440034025307681) (1565824652692350529045644796730592025000000) := rfl
  have hInt23 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9055575785015325378032739408440034025307681 : Int) * 1565824652692350529045644796730592025000000 = (9055575785015325378032739408440034025307681 : Int) * 1565824652692350529045644796730592025000000 := rfl
  have hBridge26 : ((q11EdgeS001G002082E0U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082E0AtanArgument_exact : q11EdgeS001G002082E0U / q11EdgeS001G002082Y = q11EdgeS001G002082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G002082E0U = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007800361006663448209 : Int) * 250265830883271041 * (93342237725000000000 : Int) = (3007800361006663448209 : Int) * 1251329154416355205000 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082E0U / q11EdgeS001G002082Y) = N3.frac (3007800361006663448209) (93342237725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082E0AtanArgument = N3.frac (3007800361006663448209) (93342237725000000000) := rfl
  have hInt10 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007800361006663448209 : Int) * 93342237725000000000 = (3007800361006663448209 : Int) * 93342237725000000000 := rfl
  have hBridge13 : (q11EdgeS001G002082E0U / q11EdgeS001G002082Y) = q11EdgeS001G002082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082E0LogK : Int := 3
def q11EdgeS001G002082E0LogDown : Rat := ((794845614953 : Rat) / 1099511627776)
def q11EdgeS001G002082E0LogUp : Rat := ((397422807477 : Rat) / 549755813888)
def q11EdgeS001G002082E0LogY : Rat := ((-304666012823 : Rat) / 1894357242729)
theorem q11EdgeS001G002082E0LogK_exact : logRed q11EdgeS001G002082E0LogArgument = q11EdgeS001G002082E0LogK := by
  have hBridge1 : q11EdgeS001G002082E0LogArgument = N3.frac (9055575785015325378032739408440034025307681) (1565824652692350529045644796730592025000000) := rfl
  have hInt2 : (1565824652692350529045644796730592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (77547705973372860331860372296985628802721 : Int) * 9055575785015325378032739408440034025307681 + (-448478779018136864017161758997325333360547 : Int) * 1565824652692350529045644796730592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082E0LogArgument.num = (9055575785015325378032739408440034025307681 : Int) ∧ q11EdgeS001G002082E0LogArgument.den = (1565824652692350529045644796730592025000000 : Nat) := N3.canonical hInt2 (77547705973372860331860372296985628802721) (-448478779018136864017161758997325333360547) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9055575785015325378032739408440034025307681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9055575785015325378032739408440034025307681 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9055575785015325378032739408440034025307681 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (9055575785015325378032739408440034025307681 : Int) * 1 * (6263298610769402116182579186922368100000000 : Int) = (9055575785015325378032739408440034025307681 : Int) * 1565824652692350529045644796730592025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082E0LogArgument / pow2z (2 : Int)) = N3.frac (9055575785015325378032739408440034025307681) (6263298610769402116182579186922368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6263298610769402116182579186922368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6263298610769402116182579186922368099999999 rfl
  have hInt41 : (4 : Int) * 6263298610769402116182579186922368100000000 < (9055575785015325378032739408440034025307681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2113532911968367669367901477630629675923042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G002082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G002082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9055575785015325378032739408440034025307681 : Int) - (Nat.log2 1565824652692350529045644796730592025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G002082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G002082E0LogDown_exact : rdn (q11EdgeS001G002082E0LogArgument / pow2z q11EdgeS001G002082E0LogK) = q11EdgeS001G002082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G002082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G002082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E0LogArgument = N3.frac (9055575785015325378032739408440034025307681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12526597221538804232365158373844736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9055575785015325378032739408440034025307681 : Int) * 1 * (12526597221538804232365158373844736200000000 : Int) = (9055575785015325378032739408440034025307681 : Int) * 1565824652692350529045644796730592025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E0LogArgument / pow2z q11EdgeS001G002082E0LogK) = N3.frac (9055575785015325378032739408440034025307681) (12526597221538804232365158373844736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12526597221538804232365158373844736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794845614953 : Int) * 12526597221538804232365158373844736200000000 ≤ (9055575785015325378032739408440034025307681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8577408480496446284468308219813516945747456 rfl
  have hInt18 : (9055575785015325378032739408440034025307681 : Int) * 1099511627776 < ((794845614953 : Int)+1) * 12526597221538804232365158373844736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3949188741042357947896850154031219254252543 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082E0LogArgument / pow2z q11EdgeS001G002082E0LogK)) = N3.frac (794845614953) 1099511627776 := root129_rdn_cert (794845614953 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082E0LogDown = N3.frac (794845614953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794845614953 : Int) * 1099511627776 = (794845614953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082E0LogArgument / pow2z q11EdgeS001G002082E0LogK)) = q11EdgeS001G002082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082E0LogUp_exact : rup (q11EdgeS001G002082E0LogArgument / pow2z q11EdgeS001G002082E0LogK) = q11EdgeS001G002082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G002082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G002082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E0LogArgument = N3.frac (9055575785015325378032739408440034025307681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12526597221538804232365158373844736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9055575785015325378032739408440034025307681 : Int) * 1 * (12526597221538804232365158373844736200000000 : Int) = (9055575785015325378032739408440034025307681 : Int) * 1565824652692350529045644796730592025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E0LogArgument / pow2z q11EdgeS001G002082E0LogK) = N3.frac (9055575785015325378032739408440034025307681) (12526597221538804232365158373844736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12526597221538804232365158373844736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794845614954 : Int)-1) * 12526597221538804232365158373844736200000000 < (9055575785015325378032739408440034025307681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8577408480496446284468308219813516945747455 rfl
  have hInt18 : (9055575785015325378032739408440034025307681 : Int) * 1099511627776 ≤ (794845614954 : Int) * 12526597221538804232365158373844736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3949188741042357947896850154031219254252544 rfl
  have hBridge19 : (rup (q11EdgeS001G002082E0LogArgument / pow2z q11EdgeS001G002082E0LogK)) = N3.frac (794845614954) 1099511627776 := root129_rup_cert (794845614954 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082E0LogUp = N3.frac (397422807477) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794845614954 : Int) * 549755813888 = (397422807477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082E0LogArgument / pow2z q11EdgeS001G002082E0LogK)) = q11EdgeS001G002082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082E0LogY_exact : logCoordinate q11EdgeS001G002082E0LogDown = q11EdgeS001G002082E0LogY := by
  have hBridge1 : q11EdgeS001G002082E0LogDown = N3.frac (794845614953) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794845614953 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304666012823 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082E0LogDown - (1 : Rat)) = N3.frac (-304666012823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794845614953 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894357242729 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082E0LogDown + (1 : Rat)) = N3.frac (1894357242729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304666012823 : Int) * 1099511627776 * (1894357242729 : Int) = (-304666012823 : Int) * 1099511627776 * (1894357242729 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082E0LogDown - (1 : Rat)) / (q11EdgeS001G002082E0LogDown + (1 : Rat))) = N3.frac (-304666012823) (1894357242729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082E0LogDown = ((q11EdgeS001G002082E0LogDown - (1 : Rat)) / (q11EdgeS001G002082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082E0LogDown = N3.frac (-304666012823) (1894357242729) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt23 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304666012823 : Int) * 1894357242729 = (-304666012823 : Int) * 1894357242729 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082E0LogDown = q11EdgeS001G002082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082E0LogH0 : Rat := ((33019356714693167445748356975090878346117511426605827472266800959829227151148708084862618300604377379601258340293343639016916 : Rat) / 32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055)
def q11EdgeS001G002082E0LogH1 : Rat := ((3088515981061059081197144150102679830868731151688987480349447073564316994142997538326093842261886109 : Rat) / 9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855)
def q11EdgeS001G002082E0LogH2 : Rat := ((517936341909044128563788160146729106685319578351477785184909196979767082656 : Rat) / 2541756752661806198255255932217443104831668289388569022420456461357994091655)
def q11EdgeS001G002082E0LogH3 : Rat := ((20652551043291388657365548494194215621820498563185 : Rat) / 141657709784905864399528315632675644649829087773291)
def q11EdgeS001G002082E0LogH4 : Rat := ((4478875045355910362322868 : Rat) / 39474482993878013657041851)
def q11EdgeS001G002082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082E0LogP1 : Rat := ((92821379369464400429329 : Rat) / 3588589363079819423367441)
def q11EdgeS001G002082E0LogP2 : Rat := ((8615808468050031415020962833985562959523390241 : Rat) / 12877973616809624036320755966606876786348098888481)
def q11EdgeS001G002082E0LogP3 : Rat := ((799731226387515866797607544669610978254592844979483760206138008778289 : Rat) / 46213759139305567241004653313044420087848514352519436771281026570145347121)
def q11EdgeS001G002082E0LogP4 : Rat := ((74232155558122629202409771107621182898311388814234513728143125555616329256537303582374038081 : Rat) / 165842204475244749413891733182464185374120938963584115536694621834916694920716216240293707674487361)
def q11EdgeS001G002082E0LogP5 : Rat := ((6890331072473595939531804515587790515488460267821195507607672345529101418430250954093802277536512263890879795277649 : Rat) / 595139570929571733699491637268809946058514614367315396589089230143912204422583202324808075781903170471199056217434013413201)
def q11EdgeS001G002082E0LogP6 : Rat := ((639570034459280154647175298150856618602943511649297886443291601916545822912748407408197616231215205243562387804467910836357952822357767521 : Rat) / 2135711533785748843074208996513241589376585933179335563211285386584800303080456451778261015451732459089002220079782745335540430287769135725582988641)
theorem q11EdgeS001G002082E0LogH6_exact : hsum (q11EdgeS001G002082E0LogY ^ 2) 6 0 = q11EdgeS001G002082E0LogH6 := by
  have hBridge1 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt2 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge6 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge8 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082E0LogH5_exact : hsum (q11EdgeS001G002082E0LogY ^ 2) 5 1 = q11EdgeS001G002082E0LogH5 := by
  have hBridge1 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt2 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge6 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge8 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92821379369464400429329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3588589363079819423367441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH6)) = q11EdgeS001G002082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082E0LogY ^ 2) 5 0 q11EdgeS001G002082E0LogH6 q11EdgeS001G002082E0LogH5 q11EdgeS001G002082E0LogH6_exact hBridge32
theorem q11EdgeS001G002082E0LogH4_exact : hsum (q11EdgeS001G002082E0LogY ^ 2) 4 2 = q11EdgeS001G002082E0LogH4 := by
  have hBridge1 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt2 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge6 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge8 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E0LogH4 = N3.frac (4478875045355910362322868) (39474482993878013657041851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39474482993878013657041851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92821379369464400429329 : Int) * (1 : Int) * (39474482993878013657041851 : Int) = (92821379369464400429329 : Int) * 3588589363079819423367441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH5) = N3.frac (92821379369464400429329) (39474482993878013657041851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39474482993878013657041851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39474482993878013657041851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39474482993878013657041851 + (92821379369464400429329 : Int) * 9) * (39474482993878013657041851 : Int) = (4478875045355910362322868 : Int) * 9 * 39474482993878013657041851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH5)) = N3.frac (4478875045355910362322868) (39474482993878013657041851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39474482993878013657041851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39474482993878013657041851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4478875045355910362322868 : Int) * 39474482993878013657041851 = (4478875045355910362322868 : Int) * 39474482993878013657041851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH5)) = q11EdgeS001G002082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082E0LogY ^ 2) 4 1 q11EdgeS001G002082E0LogH5 q11EdgeS001G002082E0LogH4 q11EdgeS001G002082E0LogH5_exact hBridge32
theorem q11EdgeS001G002082E0LogH3_exact : hsum (q11EdgeS001G002082E0LogY ^ 2) 3 3 = q11EdgeS001G002082E0LogH3 := by
  have hBridge1 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt2 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge6 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge8 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E0LogH3 = N3.frac (20652551043291388657365548494194215621820498563185) (141657709784905864399528315632675644649829087773291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082E0LogH4 = N3.frac (4478875045355910362322868) (39474482993878013657041851) := rfl
  have hInt19 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39474482993878013657041851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141657709784905864399528315632675644649829087773291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92821379369464400429329 : Int) * (4478875045355910362322868 : Int) * (141657709784905864399528315632675644649829087773291 : Int) = (415735359733408028861503403811980671844914595572 : Int) * 3588589363079819423367441 * 39474482993878013657041851 := rfl
  have hBridge23 : ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH4) = N3.frac (415735359733408028861503403811980671844914595572) (141657709784905864399528315632675644649829087773291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141657709784905864399528315632675644649829087773291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141657709784905864399528315632675644649829087773291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141657709784905864399528315632675644649829087773291 + (415735359733408028861503403811980671844914595572 : Int) * 7) * (141657709784905864399528315632675644649829087773291 : Int) = (20652551043291388657365548494194215621820498563185 : Int) * 7 * 141657709784905864399528315632675644649829087773291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH4)) = N3.frac (20652551043291388657365548494194215621820498563185) (141657709784905864399528315632675644649829087773291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141657709784905864399528315632675644649829087773291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141657709784905864399528315632675644649829087773291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20652551043291388657365548494194215621820498563185 : Int) * 141657709784905864399528315632675644649829087773291 = (20652551043291388657365548494194215621820498563185 : Int) * 141657709784905864399528315632675644649829087773291 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH4)) = q11EdgeS001G002082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082E0LogY ^ 2) 3 2 q11EdgeS001G002082E0LogH4 q11EdgeS001G002082E0LogH3 q11EdgeS001G002082E0LogH4_exact hBridge32
theorem q11EdgeS001G002082E0LogH2_exact : hsum (q11EdgeS001G002082E0LogY ^ 2) 2 4 = q11EdgeS001G002082E0LogH2 := by
  have hBridge1 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt2 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge6 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge8 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E0LogH2 = N3.frac (517936341909044128563788160146729106685319578351477785184909196979767082656) (2541756752661806198255255932217443104831668289388569022420456461357994091655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082E0LogH3 = N3.frac (20652551043291388657365548494194215621820498563185) (141657709784905864399528315632675644649829087773291) := rfl
  have hInt19 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141657709784905864399528315632675644649829087773291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (508351350532361239651051186443488620966333657877713804484091292271598818331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92821379369464400429329 : Int) * (20652551043291388657365548494194215621820498563185 : Int) * (508351350532361239651051186443488620966333657877713804484091292271598818331 : Int) = (1916998275336577782547394740648097143797184094752796140163580941633652865 : Int) * 3588589363079819423367441 * 141657709784905864399528315632675644649829087773291 := rfl
  have hBridge23 : ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH3) = N3.frac (1916998275336577782547394740648097143797184094752796140163580941633652865) (508351350532361239651051186443488620966333657877713804484091292271598818331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (508351350532361239651051186443488620966333657877713804484091292271598818331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2541756752661806198255255932217443104831668289388569022420456461357994091655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 508351350532361239651051186443488620966333657877713804484091292271598818331 + (1916998275336577782547394740648097143797184094752796140163580941633652865 : Int) * 5) * (2541756752661806198255255932217443104831668289388569022420456461357994091655 : Int) = (517936341909044128563788160146729106685319578351477785184909196979767082656 : Int) * 5 * 508351350532361239651051186443488620966333657877713804484091292271598818331 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH3)) = N3.frac (517936341909044128563788160146729106685319578351477785184909196979767082656) (2541756752661806198255255932217443104831668289388569022420456461357994091655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2541756752661806198255255932217443104831668289388569022420456461357994091655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2541756752661806198255255932217443104831668289388569022420456461357994091655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (517936341909044128563788160146729106685319578351477785184909196979767082656 : Int) * 2541756752661806198255255932217443104831668289388569022420456461357994091655 = (517936341909044128563788160146729106685319578351477785184909196979767082656 : Int) * 2541756752661806198255255932217443104831668289388569022420456461357994091655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH3)) = q11EdgeS001G002082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082E0LogY ^ 2) 2 3 q11EdgeS001G002082E0LogH3 q11EdgeS001G002082E0LogH2 q11EdgeS001G002082E0LogH3_exact hBridge32
theorem q11EdgeS001G002082E0LogH1_exact : hsum (q11EdgeS001G002082E0LogY ^ 2) 1 5 = q11EdgeS001G002082E0LogH1 := by
  have hBridge1 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt2 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge6 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge8 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E0LogH1 = N3.frac (3088515981061059081197144150102679830868731151688987480349447073564316994142997538326093842261886109) (9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082E0LogH2 = N3.frac (517936341909044128563788160146729106685319578351477785184909196979767082656) (2541756752661806198255255932217443104831668289388569022420456461357994091655) := rfl
  have hInt19 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2541756752661806198255255932217443104831668289388569022420456461357994091655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92821379369464400429329 : Int) * (517936341909044128563788160146729106685319578351477785184909196979767082656 : Int) * (9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 : Int) = (48075565681572008609129041757503099009847270689945362176712339924177587263200240587375868229617824 : Int) * 3588589363079819423367441 * 2541756752661806198255255932217443104831668289388569022420456461357994091655 := rfl
  have hBridge23 : ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH2) = N3.frac (48075565681572008609129041757503099009847270689945362176712339924177587263200240587375868229617824) (9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 + (48075565681572008609129041757503099009847270689945362176712339924177587263200240587375868229617824 : Int) * 3) * (9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 : Int) = (3088515981061059081197144150102679830868731151688987480349447073564316994142997538326093842261886109 : Int) * 3 * 9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH2)) = N3.frac (3088515981061059081197144150102679830868731151688987480349447073564316994142997538326093842261886109) (9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3088515981061059081197144150102679830868731151688987480349447073564316994142997538326093842261886109 : Int) * 9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 = (3088515981061059081197144150102679830868731151688987480349447073564316994142997538326093842261886109 : Int) * 9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH2)) = q11EdgeS001G002082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082E0LogY ^ 2) 1 4 q11EdgeS001G002082E0LogH2 q11EdgeS001G002082E0LogH1 q11EdgeS001G002082E0LogH2_exact hBridge32
theorem q11EdgeS001G002082E0LogH0_exact : hsum (q11EdgeS001G002082E0LogY ^ 2) 0 6 = q11EdgeS001G002082E0LogH0 := by
  have hBridge1 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt2 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge6 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge8 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E0LogH0 = N3.frac (33019356714693167445748356975090878346117511426605827472266800959829227151148708084862618300604377379601258340293343639016916) (32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082E0LogH1 = N3.frac (3088515981061059081197144150102679830868731151688987480349447073564316994142997538326093842261886109) (9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855) := rfl
  have hInt19 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92821379369464400429329 : Int) * (3088515981061059081197144150102679830868731151688987480349447073564316994142997538326093842261886109 : Int) * (32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 : Int) = (286680313566722092276316925306331312899207636403480659866893301914055907906631956998174132599703003685310248334472901290861 : Int) * 3588589363079819423367441 * 9121321246138461217764045325035530195576651642997126354518204200920418220639391893216153922096804855 := rfl
  have hBridge23 : ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH1) = N3.frac (286680313566722092276316925306331312899207636403480659866893301914055907906631956998174132599703003685310248334472901290861) (32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 + (286680313566722092276316925306331312899207636403480659866893301914055907906631956998174132599703003685310248334472901290861 : Int) * 1) * (32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 : Int) = (33019356714693167445748356975090878346117511426605827472266800959829227151148708084862618300604377379601258340293343639016916 : Int) * 1 * 32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH1)) = N3.frac (33019356714693167445748356975090878346117511426605827472266800959829227151148708084862618300604377379601258340293343639016916) (32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33019356714693167445748356975090878346117511426605827472266800959829227151148708084862618300604377379601258340293343639016916 : Int) * 32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 = (33019356714693167445748356975090878346117511426605827472266800959829227151148708084862618300604377379601258340293343639016916 : Int) * 32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082E0LogY ^ 2) * q11EdgeS001G002082E0LogH1)) = q11EdgeS001G002082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082E0LogY ^ 2) 0 5 q11EdgeS001G002082E0LogH1 q11EdgeS001G002082E0LogH0 q11EdgeS001G002082E0LogH1_exact hBridge32
theorem q11EdgeS001G002082E0LogP0_exact : (q11EdgeS001G002082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082E0LogP0 := by
  have hBridge1 : q11EdgeS001G002082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082E0LogP1_exact : (q11EdgeS001G002082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082E0LogP1 := by
  have hBridge1 : q11EdgeS001G002082E0LogP1 = N3.frac (92821379369464400429329) (3588589363079819423367441) := rfl
  have hBridge2 : q11EdgeS001G002082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt4 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge8 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge10 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92821379369464400429329 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1 * 3588589363079819423367441 := rfl
  have hBridge15 : (q11EdgeS001G002082E0LogP0 * (q11EdgeS001G002082E0LogY ^ 2)) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92821379369464400429329 : Int) * 3588589363079819423367441 = (92821379369464400429329 : Int) * 3588589363079819423367441 := rfl
  have hBridge19 : (q11EdgeS001G002082E0LogP0 * (q11EdgeS001G002082E0LogY ^ 2)) = q11EdgeS001G002082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E0LogY ^ 2) 0 q11EdgeS001G002082E0LogP0 q11EdgeS001G002082E0LogP1 q11EdgeS001G002082E0LogP0_exact hBridge19
theorem q11EdgeS001G002082E0LogP2_exact : (q11EdgeS001G002082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082E0LogP2 := by
  have hBridge1 : q11EdgeS001G002082E0LogP2 = N3.frac (8615808468050031415020962833985562959523390241) (12877973616809624036320755966606876786348098888481) := rfl
  have hBridge2 : q11EdgeS001G002082E0LogP1 = N3.frac (92821379369464400429329) (3588589363079819423367441) := rfl
  have hBridge3 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt4 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge8 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge10 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge9.trans hBridge8
  have hInt11 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12877973616809624036320755966606876786348098888481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92821379369464400429329 : Int) * (92821379369464400429329 : Int) * (12877973616809624036320755966606876786348098888481 : Int) = (8615808468050031415020962833985562959523390241 : Int) * 3588589363079819423367441 * 3588589363079819423367441 := rfl
  have hBridge15 : (q11EdgeS001G002082E0LogP1 * (q11EdgeS001G002082E0LogY ^ 2)) = N3.frac (8615808468050031415020962833985562959523390241) (12877973616809624036320755966606876786348098888481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12877973616809624036320755966606876786348098888481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12877973616809624036320755966606876786348098888481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8615808468050031415020962833985562959523390241 : Int) * 12877973616809624036320755966606876786348098888481 = (8615808468050031415020962833985562959523390241 : Int) * 12877973616809624036320755966606876786348098888481 := rfl
  have hBridge19 : (q11EdgeS001G002082E0LogP1 * (q11EdgeS001G002082E0LogY ^ 2)) = q11EdgeS001G002082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E0LogY ^ 2) 1 q11EdgeS001G002082E0LogP1 q11EdgeS001G002082E0LogP2 q11EdgeS001G002082E0LogP1_exact hBridge19
theorem q11EdgeS001G002082E0LogP3_exact : (q11EdgeS001G002082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082E0LogP3 := by
  have hBridge1 : q11EdgeS001G002082E0LogP3 = N3.frac (799731226387515866797607544669610978254592844979483760206138008778289) (46213759139305567241004653313044420087848514352519436771281026570145347121) := rfl
  have hBridge2 : q11EdgeS001G002082E0LogP2 = N3.frac (8615808468050031415020962833985562959523390241) (12877973616809624036320755966606876786348098888481) := rfl
  have hBridge3 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt4 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge8 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge10 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge9.trans hBridge8
  have hInt11 : (12877973616809624036320755966606876786348098888481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46213759139305567241004653313044420087848514352519436771281026570145347121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8615808468050031415020962833985562959523390241 : Int) * (92821379369464400429329 : Int) * (46213759139305567241004653313044420087848514352519436771281026570145347121 : Int) = (799731226387515866797607544669610978254592844979483760206138008778289 : Int) * 12877973616809624036320755966606876786348098888481 * 3588589363079819423367441 := rfl
  have hBridge15 : (q11EdgeS001G002082E0LogP2 * (q11EdgeS001G002082E0LogY ^ 2)) = N3.frac (799731226387515866797607544669610978254592844979483760206138008778289) (46213759139305567241004653313044420087848514352519436771281026570145347121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46213759139305567241004653313044420087848514352519436771281026570145347121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46213759139305567241004653313044420087848514352519436771281026570145347121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (799731226387515866797607544669610978254592844979483760206138008778289 : Int) * 46213759139305567241004653313044420087848514352519436771281026570145347121 = (799731226387515866797607544669610978254592844979483760206138008778289 : Int) * 46213759139305567241004653313044420087848514352519436771281026570145347121 := rfl
  have hBridge19 : (q11EdgeS001G002082E0LogP2 * (q11EdgeS001G002082E0LogY ^ 2)) = q11EdgeS001G002082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E0LogY ^ 2) 2 q11EdgeS001G002082E0LogP2 q11EdgeS001G002082E0LogP3 q11EdgeS001G002082E0LogP2_exact hBridge19
theorem q11EdgeS001G002082E0LogP4_exact : (q11EdgeS001G002082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082E0LogP4 := by
  have hBridge1 : q11EdgeS001G002082E0LogP4 = N3.frac (74232155558122629202409771107621182898311388814234513728143125555616329256537303582374038081) (165842204475244749413891733182464185374120938963584115536694621834916694920716216240293707674487361) := rfl
  have hBridge2 : q11EdgeS001G002082E0LogP3 = N3.frac (799731226387515866797607544669610978254592844979483760206138008778289) (46213759139305567241004653313044420087848514352519436771281026570145347121) := rfl
  have hBridge3 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt4 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge8 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge10 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge9.trans hBridge8
  have hInt11 : (46213759139305567241004653313044420087848514352519436771281026570145347121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165842204475244749413891733182464185374120938963584115536694621834916694920716216240293707674487361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799731226387515866797607544669610978254592844979483760206138008778289 : Int) * (92821379369464400429329 : Int) * (165842204475244749413891733182464185374120938963584115536694621834916694920716216240293707674487361 : Int) = (74232155558122629202409771107621182898311388814234513728143125555616329256537303582374038081 : Int) * 46213759139305567241004653313044420087848514352519436771281026570145347121 * 3588589363079819423367441 := rfl
  have hBridge15 : (q11EdgeS001G002082E0LogP3 * (q11EdgeS001G002082E0LogY ^ 2)) = N3.frac (74232155558122629202409771107621182898311388814234513728143125555616329256537303582374038081) (165842204475244749413891733182464185374120938963584115536694621834916694920716216240293707674487361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165842204475244749413891733182464185374120938963584115536694621834916694920716216240293707674487361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165842204475244749413891733182464185374120938963584115536694621834916694920716216240293707674487361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74232155558122629202409771107621182898311388814234513728143125555616329256537303582374038081 : Int) * 165842204475244749413891733182464185374120938963584115536694621834916694920716216240293707674487361 = (74232155558122629202409771107621182898311388814234513728143125555616329256537303582374038081 : Int) * 165842204475244749413891733182464185374120938963584115536694621834916694920716216240293707674487361 := rfl
  have hBridge19 : (q11EdgeS001G002082E0LogP3 * (q11EdgeS001G002082E0LogY ^ 2)) = q11EdgeS001G002082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E0LogY ^ 2) 3 q11EdgeS001G002082E0LogP3 q11EdgeS001G002082E0LogP4 q11EdgeS001G002082E0LogP3_exact hBridge19
theorem q11EdgeS001G002082E0LogP5_exact : (q11EdgeS001G002082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082E0LogP5 := by
  have hBridge1 : q11EdgeS001G002082E0LogP5 = N3.frac (6890331072473595939531804515587790515488460267821195507607672345529101418430250954093802277536512263890879795277649) (595139570929571733699491637268809946058514614367315396589089230143912204422583202324808075781903170471199056217434013413201) := rfl
  have hBridge2 : q11EdgeS001G002082E0LogP4 = N3.frac (74232155558122629202409771107621182898311388814234513728143125555616329256537303582374038081) (165842204475244749413891733182464185374120938963584115536694621834916694920716216240293707674487361) := rfl
  have hBridge3 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt4 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge8 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge10 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge9.trans hBridge8
  have hInt11 : (165842204475244749413891733182464185374120938963584115536694621834916694920716216240293707674487361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595139570929571733699491637268809946058514614367315396589089230143912204422583202324808075781903170471199056217434013413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74232155558122629202409771107621182898311388814234513728143125555616329256537303582374038081 : Int) * (92821379369464400429329 : Int) * (595139570929571733699491637268809946058514614367315396589089230143912204422583202324808075781903170471199056217434013413201 : Int) = (6890331072473595939531804515587790515488460267821195507607672345529101418430250954093802277536512263890879795277649 : Int) * 165842204475244749413891733182464185374120938963584115536694621834916694920716216240293707674487361 * 3588589363079819423367441 := rfl
  have hBridge15 : (q11EdgeS001G002082E0LogP4 * (q11EdgeS001G002082E0LogY ^ 2)) = N3.frac (6890331072473595939531804515587790515488460267821195507607672345529101418430250954093802277536512263890879795277649) (595139570929571733699491637268809946058514614367315396589089230143912204422583202324808075781903170471199056217434013413201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595139570929571733699491637268809946058514614367315396589089230143912204422583202324808075781903170471199056217434013413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595139570929571733699491637268809946058514614367315396589089230143912204422583202324808075781903170471199056217434013413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6890331072473595939531804515587790515488460267821195507607672345529101418430250954093802277536512263890879795277649 : Int) * 595139570929571733699491637268809946058514614367315396589089230143912204422583202324808075781903170471199056217434013413201 = (6890331072473595939531804515587790515488460267821195507607672345529101418430250954093802277536512263890879795277649 : Int) * 595139570929571733699491637268809946058514614367315396589089230143912204422583202324808075781903170471199056217434013413201 := rfl
  have hBridge19 : (q11EdgeS001G002082E0LogP4 * (q11EdgeS001G002082E0LogY ^ 2)) = q11EdgeS001G002082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E0LogY ^ 2) 4 q11EdgeS001G002082E0LogP4 q11EdgeS001G002082E0LogP5 q11EdgeS001G002082E0LogP4_exact hBridge19
theorem q11EdgeS001G002082E0LogP6_exact : (q11EdgeS001G002082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082E0LogP6 := by
  have hBridge1 : q11EdgeS001G002082E0LogP6 = N3.frac (639570034459280154647175298150856618602943511649297886443291601916545822912748407408197616231215205243562387804467910836357952822357767521) (2135711533785748843074208996513241589376585933179335563211285386584800303080456451778261015451732459089002220079782745335540430287769135725582988641) := rfl
  have hBridge2 : q11EdgeS001G002082E0LogP5 = N3.frac (6890331072473595939531804515587790515488460267821195507607672345529101418430250954093802277536512263890879795277649) (595139570929571733699491637268809946058514614367315396589089230143912204422583202324808075781903170471199056217434013413201) := rfl
  have hBridge3 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hInt4 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge8 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge10 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge9.trans hBridge8
  have hInt11 : (595139570929571733699491637268809946058514614367315396589089230143912204422583202324808075781903170471199056217434013413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2135711533785748843074208996513241589376585933179335563211285386584800303080456451778261015451732459089002220079782745335540430287769135725582988641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6890331072473595939531804515587790515488460267821195507607672345529101418430250954093802277536512263890879795277649 : Int) * (92821379369464400429329 : Int) * (2135711533785748843074208996513241589376585933179335563211285386584800303080456451778261015451732459089002220079782745335540430287769135725582988641 : Int) = (639570034459280154647175298150856618602943511649297886443291601916545822912748407408197616231215205243562387804467910836357952822357767521 : Int) * 595139570929571733699491637268809946058514614367315396589089230143912204422583202324808075781903170471199056217434013413201 * 3588589363079819423367441 := rfl
  have hBridge15 : (q11EdgeS001G002082E0LogP5 * (q11EdgeS001G002082E0LogY ^ 2)) = N3.frac (639570034459280154647175298150856618602943511649297886443291601916545822912748407408197616231215205243562387804467910836357952822357767521) (2135711533785748843074208996513241589376585933179335563211285386584800303080456451778261015451732459089002220079782745335540430287769135725582988641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2135711533785748843074208996513241589376585933179335563211285386584800303080456451778261015451732459089002220079782745335540430287769135725582988641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2135711533785748843074208996513241589376585933179335563211285386584800303080456451778261015451732459089002220079782745335540430287769135725582988641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (639570034459280154647175298150856618602943511649297886443291601916545822912748407408197616231215205243562387804467910836357952822357767521 : Int) * 2135711533785748843074208996513241589376585933179335563211285386584800303080456451778261015451732459089002220079782745335540430287769135725582988641 = (639570034459280154647175298150856618602943511649297886443291601916545822912748407408197616231215205243562387804467910836357952822357767521 : Int) * 2135711533785748843074208996513241589376585933179335563211285386584800303080456451778261015451732459089002220079782745335540430287769135725582988641 := rfl
  have hBridge19 : (q11EdgeS001G002082E0LogP5 * (q11EdgeS001G002082E0LogY ^ 2)) = q11EdgeS001G002082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E0LogY ^ 2) 5 q11EdgeS001G002082E0LogP5 q11EdgeS001G002082E0LogP6 q11EdgeS001G002082E0LogP5_exact hBridge19
def q11EdgeS001G002082E0LogPositive : QI := ⟨((1929607784943 : Rat) / 1099511627776), ((964803892581 : Rat) / 549755813888)⟩
theorem q11EdgeS001G002082E0LogPositive_exact : logPos q11EdgeS001G002082E0LogArgument q11EdgeS001G002082E0LogK = q11EdgeS001G002082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082E0LogArgument q11EdgeS001G002082E0LogK q11EdgeS001G002082E0LogDown q11EdgeS001G002082E0LogUp q11EdgeS001G002082E0LogY q11EdgeS001G002082E0LogH0 q11EdgeS001G002082E0LogP6 q11EdgeS001G002082E0LogPositive
    q11EdgeS001G002082E0LogDown_exact q11EdgeS001G002082E0LogUp_exact q11EdgeS001G002082E0LogY_exact q11EdgeS001G002082E0LogH0_exact q11EdgeS001G002082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E0LogDown = N3.frac (794845614953) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082E0LogUp = N3.frac (397422807477) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G002082E0LogY = N3.frac (-304666012823) (1894357242729) := rfl
  have hBridge7 : q11EdgeS001G002082E0LogH0 = N3.frac (33019356714693167445748356975090878346117511426605827472266800959829227151148708084862618300604377379601258340293343639016916) (32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055) := rfl
  have hBridge8 : q11EdgeS001G002082E0LogP6 = N3.frac (639570034459280154647175298150856618602943511649297886443291601916545822912748407408197616231215205243562387804467910836357952822357767521) (2135711533785748843074208996513241589376585933179335563211285386584800303080456451778261015451732459089002220079782745335540430287769135725582988641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794845614953 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794845614952 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894357242729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894357242728 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304666012823 : Int) * 1 < (0 : Int) * 1894357242729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304666012822 rfl
  have hBridge16 : q11EdgeS001G002082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G002082E0LogY) = N3.frac (304666012823) (1894357242729) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304666012823) (1894357242729))
  have hInt18 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304666012823 : Int) * (33019356714693167445748356975090878346117511426605827472266800959829227151148708084862618300604377379601258340293343639016916 : Int) * (62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095 : Int) = (-10059875756245919705536855083004219033788570768563140056032162858104520027122052056562638239365287707383528112130747530706273213169913868 : Int) * 1894357242729 * 32732676401126445353472040049784547033218303790202346812399907657915171243242076127864444168004674375915948091958870737726055 := rfl
  have hBridge22 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogH0) = N3.frac (-10059875756245919705536855083004219033788570768563140056032162858104520027122052056562638239365287707383528112130747530706273213169913868) (62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10059875756245919705536855083004219033788570768563140056032162858104520027122052056562638239365287707383528112130747530706273213169913868 : Int) * (62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095 : Int) = (-20119751512491839411073710166008438067577141537126280112064325716209040054244104113125276478730575414767056224261495061412546426339827736 : Int) * 1 * 62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogH0)) = N3.frac (-20119751512491839411073710166008438067577141537126280112064325716209040054244104113125276478730575414767056224261495061412546426339827736) (62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2135711533785748843074208996513241589376585933179335563211285386584800303080456451778261015451732459089002220079782745335540430287769135725582988641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4045800612406894705400560262567510312189278946409133554205182873786713148084577009037425286133615565586033040838096879851184355449040579965622759148032086841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304666012823 : Int) * (639570034459280154647175298150856618602943511649297886443291601916545822912748407408197616231215205243562387804467910836357952822357767521 : Int) * (4045800612406894705400560262567510312189278946409133554205182873786713148084577009037425286133615565586033040838096879851184355449040579965622759148032086841289 : Int) = (194855252319777599467085732427157730751718808265689639750078677051834561059402493501598763142017444653607755281036519339561852709194480640646638921783 : Int) * 1894357242729 * 2135711533785748843074208996513241589376585933179335563211285386584800303080456451778261015451732459089002220079782745335540430287769135725582988641 := rfl
  have hBridge32 : ((-q11EdgeS001G002082E0LogY) * q11EdgeS001G002082E0LogP6) = N3.frac (194855252319777599467085732427157730751718808265689639750078677051834561059402493501598763142017444653607755281036519339561852709194480640646638921783) (4045800612406894705400560262567510312189278946409133554205182873786713148084577009037425286133615565586033040838096879851184355449040579965622759148032086841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894357242729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304666012823 : Int) * (-304666012823 : Int) * (3588589363079819423367441 : Int) = (92821379369464400429329 : Int) * 1894357242729 * 1894357242729 := rfl
  have hBridge37 : (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) = N3.frac (92821379369464400429329) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G002082E0LogY ^ 2) = (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogY) := pow_two q11EdgeS001G002082E0LogY
  have hBridge39 : (q11EdgeS001G002082E0LogY ^ 2) = N3.frac (92821379369464400429329) (3588589363079819423367441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3588589363079819423367441 - (92821379369464400429329 : Int) * 1) * (3588589363079819423367441 : Int) = (3495767983710355022938112 : Int) * 1 * 3588589363079819423367441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G002082E0LogY ^ 2)) = N3.frac (3495767983710355022938112) (3588589363079819423367441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4045800612406894705400560262567510312189278946409133554205182873786713148084577009037425286133615565586033040838096879851184355449040579965622759148032086841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3588589363079819423367441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3941153143582226377762718767468779946325855393665446677056554213559346404200344640818461591191772590710720253041082456471850984660041658541127656797885849141248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3495767983710355022938112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (194855252319777599467085732427157730751718808265689639750078677051834561059402493501598763142017444653607755281036519339561852709194480640646638921783 : Int) * 3588589363079819423367441 * (3941153143582226377762718767468779946325855393665446677056554213559346404200344640818461591191772590710720253041082456471850984660041658541127656797885849141248 : Int) = (194855252319777599467085732427157730751718808265689639750078677051834561059402493501598763142017444653607755281036519339561852709194480640646638921783 : Int) * 4045800612406894705400560262567510312189278946409133554205182873786713148084577009037425286133615565586033040838096879851184355449040579965622759148032086841289 * (3495767983710355022938112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G002082E0LogY) * q11EdgeS001G002082E0LogP6) / ((1 : Rat) - (q11EdgeS001G002082E0LogY ^ 2))) = N3.frac (194855252319777599467085732427157730751718808265689639750078677051834561059402493501598763142017444653607755281036519339561852709194480640646638921783) (3941153143582226377762718767468779946325855393665446677056554213559346404200344640818461591191772590710720253041082456471850984660041658541127656797885849141248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3941153143582226377762718767468779946325855393665446677056554213559346404200344640818461591191772590710720253041082456471850984660041658541127656797885849141248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1970576571791113188881359383734389973162927696832723338528277106779673202100172320409230795595886295355360126520541228235925492330020829270563828398942924570624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (194855252319777599467085732427157730751718808265689639750078677051834561059402493501598763142017444653607755281036519339561852709194480640646638921783 : Int) * (1970576571791113188881359383734389973162927696832723338528277106779673202100172320409230795595886295355360126520541228235925492330020829270563828398942924570624 : Int) = (194855252319777599467085732427157730751718808265689639750078677051834561059402493501598763142017444653607755281036519339561852709194480640646638921783 : Int) * 1 * 3941153143582226377762718767468779946325855393665446677056554213559346404200344640818461591191772590710720253041082456471850984660041658541127656797885849141248 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G002082E0LogY) * q11EdgeS001G002082E0LogP6) / ((1 : Rat) - (q11EdgeS001G002082E0LogY ^ 2)))) = N3.frac (194855252319777599467085732427157730751718808265689639750078677051834561059402493501598763142017444653607755281036519339561852709194480640646638921783) (1970576571791113188881359383734389973162927696832723338528277106779673202100172320409230795595886295355360126520541228235925492330020829270563828398942924570624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G002082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G002082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G002082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G002082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397422807477 : Int) * 1099511627776 - (794845614953 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G002082E0LogUp - q11EdgeS001G002082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794845614953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794845614953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794845614953 : Int) = (1 : Int) * 1099511627776 * (794845614953 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G002082E0LogUp - q11EdgeS001G002082E0LogDown) / q11EdgeS001G002082E0LogDown) = N3.frac (1) (794845614953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1970576571791113188881359383734389973162927696832723338528277106779673202100172320409230795595886295355360126520541228235925492330020829270563828398942924570624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (108381711448511225388474766105391448523961023325799783619055240872882026115509477622507693757773746244544806958629767552975902078151145609881010561941860851384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20119751512491839411073710166008438067577141537126280112064325716209040054244104113125276478730575414767056224261495061412546426339827736 : Int) * 1970576571791113188881359383734389973162927696832723338528277106779673202100172320409230795595886295355360126520541228235925492330020829270563828398942924570624 - (194855252319777599467085732427157730751718808265689639750078677051834561059402493501598763142017444653607755281036519339561852709194480640646638921783 : Int) * 62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095) * (108381711448511225388474766105391448523961023325799783619055240872882026115509477622507693757773746244544806958629767552975902078151145609881010561941860851384320 : Int) = (-35166991599505520532174920891646910076829820108884215234311681087587993140267325636165986310780815611654229631337732124435539792904320949033032911230064475235281 : Int) * 62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095 * 1970576571791113188881359383734389973162927696832723338528277106779673202100172320409230795595886295355360126520541228235925492330020829270563828398942924570624 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082E0LogY) * q11EdgeS001G002082E0LogP6) / ((1 : Rat) - (q11EdgeS001G002082E0LogY ^ 2))))) = N3.frac (-35166991599505520532174920891646910076829820108884215234311681087587993140267325636165986310780815611654229631337732124435539792904320949033032911230064475235281) (108381711448511225388474766105391448523961023325799783619055240872882026115509477622507693757773746244544806958629767552975902078151145609881010561941860851384320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G002082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (108381711448511225388474766105391448523961023325799783619055240872882026115509477622507693757773746244544806958629767552975902078151145609881010561941860851384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10336085457659838236663319216288704731365301449375131952195667350090220080901096117258805633332609772161942191946961169526663024726023255336857849306284032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35166991599505520532174920891646910076829820108884215234311681087587993140267325636165986310780815611654229631337732124435539792904320949033032911230064475235281 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 108381711448511225388474766105391448523961023325799783619055240872882026115509477622507693757773746244544806958629767552975902078151145609881010561941860851384320) * (10336085457659838236663319216288704731365301449375131952195667350090220080901096117258805633332609772161942191946961169526663024726023255336857849306284032000000000000000000000 : Int) = (18139499811638430171343234356129653238526036564126811788559156899536071415618142531312698187687486130204233142820426850135625967003739635050514654150401586438234469321466097407 : Int) * 108381711448511225388474766105391448523961023325799783619055240872882026115509477622507693757773746244544806958629767552975902078151145609881010561941860851384320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082E0LogY) * q11EdgeS001G002082E0LogP6) / ((1 : Rat) - (q11EdgeS001G002082E0LogY ^ 2))))) + ((q11EdgeS001G002082E0LogK : Rat) * L2.lo)) = N3.frac (18139499811638430171343234356129653238526036564126811788559156899536071415618142531312698187687486130204233142820426850135625967003739635050514654150401586438234469321466097407) (10336085457659838236663319216288704731365301449375131952195667350090220080901096117258805633332609772161942191946961169526663024726023255336857849306284032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1970576571791113188881359383734389973162927696832723338528277106779673202100172320409230795595886295355360126520541228235925492330020829270563828398942924570624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36127237149503741796158255368463816174653674441933261206351746957627342038503159207502564585924582081514935652876589184325300692717048536627003520647286950461440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20119751512491839411073710166008438067577141537126280112064325716209040054244104113125276478730575414767056224261495061412546426339827736 : Int) * 1970576571791113188881359383734389973162927696832723338528277106779673202100172320409230795595886295355360126520541228235925492330020829270563828398942924570624 + (194855252319777599467085732427157730751718808265689639750078677051834561059402493501598763142017444653607755281036519339561852709194480640646638921783 : Int) * 62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095) * (36127237149503741796158255368463816174653674441933261206351746957627342038503159207502564585924582081514935652876589184325300692717048536627003520647286950461440 : Int) = (-11722330526023814258999794983422493169947489908731715441695273571693112888188507973210570675201650555344103573146959681173840888517505717007213346919644731279717 : Int) * 62007382614378499809488187575504514408359643139142007792522891298142395948925930308258801301177499392343614271341094907191251669142604095 * 1970576571791113188881359383734389973162927696832723338528277106779673202100172320409230795595886295355360126520541228235925492330020829270563828398942924570624 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082E0LogY) * q11EdgeS001G002082E0LogP6) / ((1 : Rat) - (q11EdgeS001G002082E0LogY ^ 2))))) = N3.frac (-11722330526023814258999794983422493169947489908731715441695273571693112888188507973210570675201650555344103573146959681173840888517505717007213346919644731279717) (36127237149503741796158255368463816174653674441933261206351746957627342038503159207502564585924582081514935652876589184325300692717048536627003520647286950461440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36127237149503741796158255368463816174653674441933261206351746957627342038503159207502564585924582081514935652876589184325300692717048536627003520647286950461440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794845614953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36127237149503741796158255368463816174653674441933261206351746957627342038503159207502564585924582081514935652876589184325300692717048536627003520647286950461440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11722330526023814258999794983422493169947489908731715441695273571693112888188507973210570675201650555344103573146959681173840888517505717007213346919644731279717 : Int) * 794845614953 + (1 : Int) * 36127237149503741796158255368463816174653674441933261206351746957627342038503159207502564585924582081514935652876589184325300692717048536627003520647286950461440) * (36127237149503741796158255368463816174653674441933261206351746957627342038503159207502564585924582081514935652876589184325300692717048536627003520647286950461440 : Int) = (-11722330525978362366871485285537088327940431917037334137155310572061127741059866338880677170006924709960812760358705695707840014245553745826622772507134749051237 : Int) * 36127237149503741796158255368463816174653674441933261206351746957627342038503159207502564585924582081514935652876589184325300692717048536627003520647286950461440 * 794845614953 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082E0LogY) * q11EdgeS001G002082E0LogP6) / ((1 : Rat) - (q11EdgeS001G002082E0LogY ^ 2))))) + ((q11EdgeS001G002082E0LogUp - q11EdgeS001G002082E0LogDown) / q11EdgeS001G002082E0LogDown)) = N3.frac (-11722330525978362366871485285537088327940431917037334137155310572061127741059866338880677170006924709960812760358705695707840014245553745826622772507134749051237) (36127237149503741796158255368463816174653674441933261206351746957627342038503159207502564585924582081514935652876589184325300692717048536627003520647286950461440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G002082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36127237149503741796158255368463816174653674441933261206351746957627342038503159207502564585924582081514935652876589184325300692717048536627003520647286950461440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3445361819219946078887773072096234910455100483125043984065222450030073360300365372419601877777536590720647397315653723175554341575341085112285949768761344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11722330525978362366871485285537088327940431917037334137155310572061127741059866338880677170006924709960812760358705695707840014245553745826622772507134749051237 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 36127237149503741796158255368463816174653674441933261206351746957627342038503159207502564585924582081514935652876589184325300692717048536627003520647286950461440) * (3445361819219946078887773072096234910455100483125043984065222450030073360300365372419601877777536590720647397315653723175554341575341085112285949768761344000000000000000000000 : Int) = (6046499937898515669039079133717576710751238562861974879850377956780159170626862416943869241957108322120973401107649972410958465284114898994425991053493137484289630276936910251 : Int) * 36127237149503741796158255368463816174653674441933261206351746957627342038503159207502564585924582081514935652876589184325300692717048536627003520647286950461440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082E0LogY) * q11EdgeS001G002082E0LogP6) / ((1 : Rat) - (q11EdgeS001G002082E0LogY ^ 2))))) + ((q11EdgeS001G002082E0LogUp - q11EdgeS001G002082E0LogDown) / q11EdgeS001G002082E0LogDown)) + ((q11EdgeS001G002082E0LogK : Rat) * L2.hi)) = N3.frac (6046499937898515669039079133717576710751238562861974879850377956780159170626862416943869241957108322120973401107649972410958465284114898994425991053493137484289630276936910251) (3445361819219946078887773072096234910455100483125043984065222450030073360300365372419601877777536590720647397315653723175554341575341085112285949768761344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10336085457659838236663319216288704731365301449375131952195667350090220080901096117258805633332609772161942191946961169526663024726023255336857849306284032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929607784943 : Int) * 10336085457659838236663319216288704731365301449375131952195667350090220080901096117258805633332609772161942191946961169526663024726023255336857849306284032000000000000000000000 ≤ (18139499811638430171343234356129653238526036564126811788559156899536071415618142531312698187687486130204233142820426850135625967003739635050514654150401586438234469321466097407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 460875031307791111788053713829271682549219979239495549831099899546185556700103206165646575478284900705938785381562429013658434019173465888102470865017271196722978768742776832 rfl
  have hInt115 : (18139499811638430171343234356129653238526036564126811788559156899536071415618142531312698187687486130204233142820426850135625967003739635050514654150401586438234469321466097407 : Int) * 1099511627776 < ((1929607784943 : Int)+1) * 10336085457659838236663319216288704731365301449375131952195667350090220080901096117258805633332609772161942191946961169526663024726023255336857849306284032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9875210426352047124875265502459433048816081470135636402364567450544034524200992911093159057854324871456003406565398740513004590706849789448755378441266760803277021231257223167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082E0LogY) * q11EdgeS001G002082E0LogP6) / ((1 : Rat) - (q11EdgeS001G002082E0LogY ^ 2))))) + ((q11EdgeS001G002082E0LogK : Rat) * L2.lo))) = N3.frac (1929607784943) 1099511627776 := root129_rdn_cert (1929607784943 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3445361819219946078887773072096234910455100483125043984065222450030073360300365372419601877777536590720647397315653723175554341575341085112285949768761344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929607785162 : Int)-1) * 3445361819219946078887773072096234910455100483125043984065222450030073360300365372419601877777536590720647397315653723175554341575341085112285949768761344000000000000000000000 < (6046499937898515669039079133717576710751238562861974879850377956780159170626862416943869241957108322120973401107649972410958465284114898994425991053493137484289630276936910251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3006041962917204138696118489808626281855723455509821818877930864778850391904378528250361330084243835173425000009604759272388052130664450989375583963036628832115861333030731775 rfl
  have hInt119 : (6046499937898515669039079133717576710751238562861974879850377956780159170626862416943869241957108322120973401107649972410958465284114898994425991053493137484289630276936910251 : Int) * 1099511627776 ≤ (1929607785162 : Int) * 3445361819219946078887773072096234910455100483125043984065222450030073360300365372419601877777536590720647397315653723175554341575341085112285949768761344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439319856302741940191654582287608628599377027615222165187291585251222968395986844169240547693292755547222397306048963903166289444676634122910365805724715167884138666969268224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082E0LogY) * q11EdgeS001G002082E0LogP6) / ((1 : Rat) - (q11EdgeS001G002082E0LogY ^ 2))))) + ((q11EdgeS001G002082E0LogUp - q11EdgeS001G002082E0LogDown) / q11EdgeS001G002082E0LogDown)) + ((q11EdgeS001G002082E0LogK : Rat) * L2.hi))) = N3.frac (1929607785162) 1099511627776 := root129_rup_cert (1929607785162 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G002082E0LogPositive.lo = N3.frac (1929607784943) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G002082E0LogPositive.hi = N3.frac (964803892581) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929607784943 : Int) * 1099511627776 = (1929607784943 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082E0LogY) * q11EdgeS001G002082E0LogP6) / ((1 : Rat) - (q11EdgeS001G002082E0LogY ^ 2))))) + ((q11EdgeS001G002082E0LogK : Rat) * L2.lo))) = q11EdgeS001G002082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929607785162 : Int) * 549755813888 = (964803892581 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G002082E0LogY * q11EdgeS001G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082E0LogY) * q11EdgeS001G002082E0LogP6) / ((1 : Rat) - (q11EdgeS001G002082E0LogY ^ 2))))) + ((q11EdgeS001G002082E0LogUp - q11EdgeS001G002082E0LogDown) / q11EdgeS001G002082E0LogDown)) + ((q11EdgeS001G002082E0LogK : Rat) * L2.hi))) = q11EdgeS001G002082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G002082E0LogValue : QI := ⟨((1929607784943 : Rat) / 1099511627776), ((964803892581 : Rat) / 549755813888)⟩
theorem q11EdgeS001G002082E0LogValue_exact : logI q11EdgeS001G002082E0LogArgument = q11EdgeS001G002082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082E0LogArgument q11EdgeS001G002082E0LogK q11EdgeS001G002082E0LogPositive q11EdgeS001G002082E0LogValue q11EdgeS001G002082E0LogK_exact q11EdgeS001G002082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E0LogArgument = N3.frac (9055575785015325378032739408440034025307681) (1565824652692350529045644796730592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt7 : (0 : Int) * 1565824652692350529045644796730592025000000 < (9055575785015325378032739408440034025307681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9055575785015325378032739408440034025307680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082E0LogPositive.lo = N3.frac (1929607784943) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G002082E0LogPositive.hi = N3.frac (964803892581) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G002082E0LogValue.lo = N3.frac (1929607784943) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G002082E0LogValue.hi = N3.frac (964803892581) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1929607784943 : Int) * 1099511627776 = (1929607784943 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G002082E0LogPositive.lo = q11EdgeS001G002082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (964803892581 : Int) * 549755813888 = (964803892581 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G002082E0LogPositive.hi = q11EdgeS001G002082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082E0AtanMagnitude : Rat := ((3007800361006663448209 : Rat) / 93342237725000000000)
def q11EdgeS001G002082E0AtanReduced : Rat := ((93342237725000000000 : Rat) / 3007800361006663448209)
def q11EdgeS001G002082E0AtanRatio : Rat := ((93342237725000000000 : Rat) / 3007800361006663448209)
def q11EdgeS001G002082E0AtanDown : Rat := ((34121571721 : Rat) / 1099511627776)
def q11EdgeS001G002082E0AtanUp : Rat := ((17060785861 : Rat) / 549755813888)
def q11EdgeS001G002082E0AtanIndex : Nat := 0
theorem q11EdgeS001G002082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082E0AtanArgument = q11EdgeS001G002082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082E0AtanArgument = N3.frac (3007800361006663448209) (93342237725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (0 : Int) * 93342237725000000000 ≤ (3007800361006663448209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007800361006663448209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082E0AtanMagnitude = N3.frac (3007800361006663448209) (93342237725000000000) := rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007800361006663448209 : Int) * 93342237725000000000 = (3007800361006663448209 : Int) * 93342237725000000000 := rfl
  have hBridge11 : q11EdgeS001G002082E0AtanArgument = q11EdgeS001G002082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082E0AtanMagnitude = q11EdgeS001G002082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G002082E0AtanMagnitude = N3.frac (3007800361006663448209) (93342237725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (1 : Int) * 93342237725000000000 < (3007800361006663448209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2914458123281663448208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007800361006663448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007800361006663448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93342237725000000000 * (3007800361006663448209 : Int) = (93342237725000000000 : Int) * 1 * (3007800361006663448209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082E0AtanMagnitude) = N3.frac (93342237725000000000) (3007800361006663448209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082E0AtanReduced = N3.frac (93342237725000000000) (3007800361006663448209) := rfl
  have hInt14 : (3007800361006663448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007800361006663448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93342237725000000000 : Int) * 3007800361006663448209 = (93342237725000000000 : Int) * 3007800361006663448209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082E0AtanMagnitude) = q11EdgeS001G002082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082E0AtanIndex_exact : atIdx q11EdgeS001G002082E0AtanReduced = q11EdgeS001G002082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G002082E0AtanReduced = N3.frac (93342237725000000000) (3007800361006663448209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007800361006663448209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007800361006663448208 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (93342237725000000000 : Int) * 8 < (1 : Int) * 3007800361006663448209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2261062459206663448208 rfl
  have hBridge13 : q11EdgeS001G002082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082E0AtanIndex]
theorem q11EdgeS001G002082E0AtanRatio_exact : (q11EdgeS001G002082E0AtanReduced - (q11EdgeS001G002082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082E0AtanReduced * ((q11EdgeS001G002082E0AtanIndex : Rat) / 4)) = q11EdgeS001G002082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G002082E0AtanReduced = N3.frac (93342237725000000000) (3007800361006663448209) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007800361006663448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007800361006663448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93342237725000000000 : Int) * 1 - (0 : Int) * 3007800361006663448209) * (3007800361006663448209 : Int) = (93342237725000000000 : Int) * 3007800361006663448209 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082E0AtanReduced - ((q11EdgeS001G002082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (93342237725000000000) (3007800361006663448209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007800361006663448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93342237725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007800361006663448209 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082E0AtanReduced * ((q11EdgeS001G002082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082E0AtanReduced * ((q11EdgeS001G002082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007800361006663448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007800361006663448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (93342237725000000000 : Int) * 1 * (3007800361006663448209 : Int) = (93342237725000000000 : Int) * 3007800361006663448209 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082E0AtanReduced - ((q11EdgeS001G002082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082E0AtanReduced * ((q11EdgeS001G002082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (93342237725000000000) (3007800361006663448209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082E0AtanRatio = N3.frac (93342237725000000000) (3007800361006663448209) := rfl
  have hInt35 : (3007800361006663448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007800361006663448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (93342237725000000000 : Int) * 3007800361006663448209 = (93342237725000000000 : Int) * 3007800361006663448209 := rfl
  have hBridge38 : ((q11EdgeS001G002082E0AtanReduced - ((q11EdgeS001G002082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082E0AtanReduced * ((q11EdgeS001G002082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082E0AtanDown_exact : rdn q11EdgeS001G002082E0AtanRatio = q11EdgeS001G002082E0AtanDown := by
  have hBridge1 : q11EdgeS001G002082E0AtanRatio = N3.frac (93342237725000000000) (3007800361006663448209) := rfl
  have hInt2 : 0 < (3007800361006663448209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34121571721 : Int) * 3007800361006663448209 ≤ (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730546442627437502311 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 < ((34121571721 : Int)+1) * 3007800361006663448209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2277253918379225945897 rfl
  have hBridge5 : (rdn q11EdgeS001G002082E0AtanRatio) = N3.frac (34121571721) 1099511627776 := root129_rdn_cert (34121571721 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34121571721 : Int) * 1099511627776 = (34121571721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082E0AtanRatio) = q11EdgeS001G002082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082E0AtanUp_exact : rup q11EdgeS001G002082E0AtanRatio = q11EdgeS001G002082E0AtanUp := by
  have hBridge1 : q11EdgeS001G002082E0AtanRatio = N3.frac (93342237725000000000) (3007800361006663448209) := rfl
  have hInt2 : 0 < (3007800361006663448209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34121571722 : Int)-1) * 3007800361006663448209 < (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730546442627437502310 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 ≤ (34121571722 : Int) * 3007800361006663448209 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2277253918379225945898 rfl
  have hBridge5 : (rup q11EdgeS001G002082E0AtanRatio) = N3.frac (34121571722) 1099511627776 := root129_rup_cert (34121571722 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082E0AtanUp = N3.frac (17060785861) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34121571722 : Int) * 549755813888 = (17060785861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082E0AtanRatio) = q11EdgeS001G002082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082E0AtanH0 : Rat := ((8944625127645472955181215087778744061398100249651450559690469498381658114016672438909838110755562391234712056186249452236693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G002082E0AtanH1 : Rat := ((2465640430833501249475602532869426971936181787212756103288127101520805258702837779401786094328815867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G002082E0AtanH2 : Rat := ((1223583354541406140861065512443759950163583472173046361758761188104275090293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G002082E0AtanH3 : Rat := ((144580367673501429297064527016445665999192728488095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G002082E0AtanH4 : Rat := ((13287705480850518799651367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G002082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082E0AtanP1 : Rat := ((1164281656711346901841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G002082E0AtanP2 : Rat := ((1355551776154518634237832272150789289189281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G002082E0AtanP3 : Rat := ((1578244067699191823605863227027748290470628486576937633976366321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G002082E0AtanP4 : Rat := ((1837520617835670194156251894134960513208891515077236437629348886287072615858245296961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G002082E0AtanP5 : Rat := ((2139391549174971828088446637527505241767150166894490144010703715259941557538082610620119164643816362605201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G002082E0AtanP6 : Rat := ((2490854337227691184090597575137328125364782740865543305292662251603521236866005765887034632364978096365487650310607578783075041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G002082E0AtanH6_exact : hsum (-q11EdgeS001G002082E0AtanDown ^ 2) 6 0 = q11EdgeS001G002082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge8 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (-1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082E0AtanH5_exact : hsum (-q11EdgeS001G002082E0AtanDown ^ 2) 5 1 = q11EdgeS001G002082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge8 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (-1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1164281656711346901841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH6)) = q11EdgeS001G002082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082E0AtanDown ^ 2) 5 0 q11EdgeS001G002082E0AtanH6 q11EdgeS001G002082E0AtanH5 q11EdgeS001G002082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_706a21f65281bc01 : q11EdgeS001G002082E0AtanH4 = N3.frac (13287705480850518799651367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanH4_exact : hsum (-q11EdgeS001G002082E0AtanDown ^ 2) 4 2 = q11EdgeS001G002082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge8 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (-1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E0AtanH4 = N3.frac (13287705480850518799651367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_706a21f65281bc01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1164281656711346901841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1164281656711346901841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH5) = N3.frac (-1164281656711346901841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1164281656711346901841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287705480850518799651367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH5)) = N3.frac (13287705480850518799651367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287705480850518799651367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287705480850518799651367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH5)) = q11EdgeS001G002082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082E0AtanDown ^ 2) 4 1 q11EdgeS001G002082E0AtanH5 q11EdgeS001G002082E0AtanH4 q11EdgeS001G002082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fe7556bcf848a4da : q11EdgeS001G002082E0AtanH3 = N3.frac (144580367673501429297064527016445665999192728488095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanH3_exact : hsum (-q11EdgeS001G002082E0AtanDown ^ 2) 3 3 = q11EdgeS001G002082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge8 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (-1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E0AtanH3 = N3.frac (144580367673501429297064527016445665999192728488095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe7556bcf848a4da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082E0AtanH4 = N3.frac (13287705480850518799651367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_706a21f65281bc01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1164281656711346901841 : Int) * (13287705480850518799651367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15470631751137086442895917495193278106370466647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH4) = N3.frac (-15470631751137086442895917495193278106370466647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15470631751137086442895917495193278106370466647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144580367673501429297064527016445665999192728488095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH4)) = N3.frac (144580367673501429297064527016445665999192728488095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144580367673501429297064527016445665999192728488095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144580367673501429297064527016445665999192728488095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH4)) = q11EdgeS001G002082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082E0AtanDown ^ 2) 3 2 q11EdgeS001G002082E0AtanH4 q11EdgeS001G002082E0AtanH3 q11EdgeS001G002082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6fe9eac9c8449aab : q11EdgeS001G002082E0AtanH2 = N3.frac (1223583354541406140861065512443759950163583472173046361758761188104275090293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanH2_exact : hsum (-q11EdgeS001G002082E0AtanDown ^ 2) 2 4 = q11EdgeS001G002082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge8 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (-1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E0AtanH2 = N3.frac (1223583354541406140861065512443759950163583472173046361758761188104275090293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6fe9eac9c8449aab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082E0AtanH3 = N3.frac (144580367673501429297064527016445665999192728488095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe7556bcf848a4da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1164281656711346901841 : Int) * (144580367673501429297064527016445665999192728488095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-168332270002839908031931114216516260972573672351515243902381878302082895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH3) = N3.frac (-168332270002839908031931114216516260972573672351515243902381878302082895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-168332270002839908031931114216516260972573672351515243902381878302082895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223583354541406140861065512443759950163583472173046361758761188104275090293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH3)) = N3.frac (1223583354541406140861065512443759950163583472173046361758761188104275090293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223583354541406140861065512443759950163583472173046361758761188104275090293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223583354541406140861065512443759950163583472173046361758761188104275090293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH3)) = q11EdgeS001G002082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082E0AtanDown ^ 2) 2 3 q11EdgeS001G002082E0AtanH3 q11EdgeS001G002082E0AtanH2 q11EdgeS001G002082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee3c16a54331fb1a : q11EdgeS001G002082E0AtanH1 = N3.frac (2465640430833501249475602532869426971936181787212756103288127101520805258702837779401786094328815867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanH1_exact : hsum (-q11EdgeS001G002082E0AtanDown ^ 2) 1 5 = q11EdgeS001G002082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge8 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (-1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E0AtanH1 = N3.frac (2465640430833501249475602532869426971936181787212756103288127101520805258702837779401786094328815867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee3c16a54331fb1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082E0AtanH2 = N3.frac (1223583354541406140861065512443759950163583472173046361758761188104275090293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6fe9eac9c8449aab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1164281656711346901841 : Int) * (1223583354541406140861065512443759950163583472173046361758761188104275090293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1424595655149895690647537756405720429941936109177846000705955513858524573802055874735116082929413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH2) = N3.frac (-1424595655149895690647537756405720429941936109177846000705955513858524573802055874735116082929413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1424595655149895690647537756405720429941936109177846000705955513858524573802055874735116082929413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465640430833501249475602532869426971936181787212756103288127101520805258702837779401786094328815867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH2)) = N3.frac (2465640430833501249475602532869426971936181787212756103288127101520805258702837779401786094328815867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465640430833501249475602532869426971936181787212756103288127101520805258702837779401786094328815867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465640430833501249475602532869426971936181787212756103288127101520805258702837779401786094328815867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH2)) = q11EdgeS001G002082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082E0AtanDown ^ 2) 1 4 q11EdgeS001G002082E0AtanH2 q11EdgeS001G002082E0AtanH1 q11EdgeS001G002082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d075e3909ad22fc5 : q11EdgeS001G002082E0AtanH0 = N3.frac (8944625127645472955181215087778744061398100249651450559690469498381658114016672438909838110755562391234712056186249452236693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanH0_exact : hsum (-q11EdgeS001G002082E0AtanDown ^ 2) 0 6 = q11EdgeS001G002082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge8 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (-1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E0AtanH0 = N3.frac (8944625127645472955181215087778744061398100249651450559690469498381658114016672438909838110755562391234712056186249452236693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d075e3909ad22fc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082E0AtanH1 = N3.frac (2465640430833501249475602532869426971936181787212756103288127101520805258702837779401786094328815867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee3c16a54331fb1a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1164281656711346901841 : Int) * (2465640430833501249475602532869426971936181787212756103288127101520805258702837779401786094328815867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2870699925665307976544843211692083154330322501808912267765172031685896271682300481883038360115194690692434699320612311147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH1) = N3.frac (-2870699925665307976544843211692083154330322501808912267765172031685896271682300481883038360115194690692434699320612311147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2870699925665307976544843211692083154330322501808912267765172031685896271682300481883038360115194690692434699320612311147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944625127645472955181215087778744061398100249651450559690469498381658114016672438909838110755562391234712056186249452236693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH1)) = N3.frac (8944625127645472955181215087778744061398100249651450559690469498381658114016672438909838110755562391234712056186249452236693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944625127645472955181215087778744061398100249651450559690469498381658114016672438909838110755562391234712056186249452236693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944625127645472955181215087778744061398100249651450559690469498381658114016672438909838110755562391234712056186249452236693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082E0AtanDown ^ 2)) * q11EdgeS001G002082E0AtanH1)) = q11EdgeS001G002082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082E0AtanDown ^ 2) 0 5 q11EdgeS001G002082E0AtanH1 q11EdgeS001G002082E0AtanH0 q11EdgeS001G002082E0AtanH1_exact hBridge33
theorem q11EdgeS001G002082E0AtanP0_exact : (q11EdgeS001G002082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G002082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_97c4a5e2e4429a16 : q11EdgeS001G002082E0AtanP1 = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanP1_exact : (q11EdgeS001G002082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G002082E0AtanP1 = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97c4a5e2e4429a16
  have hBridge2 : q11EdgeS001G002082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge10 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1164281656711346901841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E0AtanP0 * (q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1164281656711346901841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1164281656711346901841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082E0AtanP0 * (q11EdgeS001G002082E0AtanDown ^ 2)) = q11EdgeS001G002082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E0AtanDown ^ 2) 0 q11EdgeS001G002082E0AtanP0 q11EdgeS001G002082E0AtanP1 q11EdgeS001G002082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ff23b57409995720 : q11EdgeS001G002082E0AtanP2 = N3.frac (1355551776154518634237832272150789289189281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanP2_exact : (q11EdgeS001G002082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G002082E0AtanP2 = N3.frac (1355551776154518634237832272150789289189281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff23b57409995720
  have hBridge2 : q11EdgeS001G002082E0AtanP1 = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97c4a5e2e4429a16
  have hBridge3 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge10 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1164281656711346901841 : Int) * (1164281656711346901841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1355551776154518634237832272150789289189281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E0AtanP1 * (q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (1355551776154518634237832272150789289189281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1355551776154518634237832272150789289189281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1355551776154518634237832272150789289189281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082E0AtanP1 * (q11EdgeS001G002082E0AtanDown ^ 2)) = q11EdgeS001G002082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E0AtanDown ^ 2) 1 q11EdgeS001G002082E0AtanP1 q11EdgeS001G002082E0AtanP2 q11EdgeS001G002082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_497de6cd9fff6307 : q11EdgeS001G002082E0AtanP3 = N3.frac (1578244067699191823605863227027748290470628486576937633976366321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanP3_exact : (q11EdgeS001G002082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G002082E0AtanP3 = N3.frac (1578244067699191823605863227027748290470628486576937633976366321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_497de6cd9fff6307
  have hBridge2 : q11EdgeS001G002082E0AtanP2 = N3.frac (1355551776154518634237832272150789289189281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff23b57409995720
  have hBridge3 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge10 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1355551776154518634237832272150789289189281 : Int) * (1164281656711346901841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1578244067699191823605863227027748290470628486576937633976366321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E0AtanP2 * (q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (1578244067699191823605863227027748290470628486576937633976366321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1578244067699191823605863227027748290470628486576937633976366321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1578244067699191823605863227027748290470628486576937633976366321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082E0AtanP2 * (q11EdgeS001G002082E0AtanDown ^ 2)) = q11EdgeS001G002082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E0AtanDown ^ 2) 2 q11EdgeS001G002082E0AtanP2 q11EdgeS001G002082E0AtanP3 q11EdgeS001G002082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c61d203db390fd7 : q11EdgeS001G002082E0AtanP4 = N3.frac (1837520617835670194156251894134960513208891515077236437629348886287072615858245296961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanP4_exact : (q11EdgeS001G002082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G002082E0AtanP4 = N3.frac (1837520617835670194156251894134960513208891515077236437629348886287072615858245296961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c61d203db390fd7
  have hBridge2 : q11EdgeS001G002082E0AtanP3 = N3.frac (1578244067699191823605863227027748290470628486576937633976366321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_497de6cd9fff6307
  have hBridge3 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge10 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1578244067699191823605863227027748290470628486576937633976366321 : Int) * (1164281656711346901841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1837520617835670194156251894134960513208891515077236437629348886287072615858245296961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E0AtanP3 * (q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (1837520617835670194156251894134960513208891515077236437629348886287072615858245296961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1837520617835670194156251894134960513208891515077236437629348886287072615858245296961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1837520617835670194156251894134960513208891515077236437629348886287072615858245296961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082E0AtanP3 * (q11EdgeS001G002082E0AtanDown ^ 2)) = q11EdgeS001G002082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E0AtanDown ^ 2) 3 q11EdgeS001G002082E0AtanP3 q11EdgeS001G002082E0AtanP4 q11EdgeS001G002082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0dd3004657d8e880 : q11EdgeS001G002082E0AtanP5 = N3.frac (2139391549174971828088446637527505241767150166894490144010703715259941557538082610620119164643816362605201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanP5_exact : (q11EdgeS001G002082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G002082E0AtanP5 = N3.frac (2139391549174971828088446637527505241767150166894490144010703715259941557538082610620119164643816362605201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0dd3004657d8e880
  have hBridge2 : q11EdgeS001G002082E0AtanP4 = N3.frac (1837520617835670194156251894134960513208891515077236437629348886287072615858245296961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c61d203db390fd7
  have hBridge3 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge10 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1837520617835670194156251894134960513208891515077236437629348886287072615858245296961 : Int) * (1164281656711346901841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2139391549174971828088446637527505241767150166894490144010703715259941557538082610620119164643816362605201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E0AtanP4 * (q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (2139391549174971828088446637527505241767150166894490144010703715259941557538082610620119164643816362605201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2139391549174971828088446637527505241767150166894490144010703715259941557538082610620119164643816362605201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2139391549174971828088446637527505241767150166894490144010703715259941557538082610620119164643816362605201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082E0AtanP4 * (q11EdgeS001G002082E0AtanDown ^ 2)) = q11EdgeS001G002082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E0AtanDown ^ 2) 4 q11EdgeS001G002082E0AtanP4 q11EdgeS001G002082E0AtanP5 q11EdgeS001G002082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_99532f888cfd55ab : q11EdgeS001G002082E0AtanP6 = N3.frac (2490854337227691184090597575137328125364782740865543305292662251603521236866005765887034632364978096365487650310607578783075041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanP6_exact : (q11EdgeS001G002082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G002082E0AtanP6 = N3.frac (2490854337227691184090597575137328125364782740865543305292662251603521236866005765887034632364978096365487650310607578783075041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_99532f888cfd55ab
  have hBridge2 : q11EdgeS001G002082E0AtanP5 = N3.frac (2139391549174971828088446637527505241767150166894490144010703715259941557538082610620119164643816362605201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0dd3004657d8e880
  have hBridge3 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34121571721 : Int) * (34121571721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1164281656711346901841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E0AtanDown ^ 2) = (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanDown) := pow_two q11EdgeS001G002082E0AtanDown
  have hBridge10 : (q11EdgeS001G002082E0AtanDown ^ 2) = N3.frac (1164281656711346901841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2139391549174971828088446637527505241767150166894490144010703715259941557538082610620119164643816362605201 : Int) * (1164281656711346901841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2490854337227691184090597575137328125364782740865543305292662251603521236866005765887034632364978096365487650310607578783075041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E0AtanP5 * (q11EdgeS001G002082E0AtanDown ^ 2)) = N3.frac (2490854337227691184090597575137328125364782740865543305292662251603521236866005765887034632364978096365487650310607578783075041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2490854337227691184090597575137328125364782740865543305292662251603521236866005765887034632364978096365487650310607578783075041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2490854337227691184090597575137328125364782740865543305292662251603521236866005765887034632364978096365487650310607578783075041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082E0AtanP5 * (q11EdgeS001G002082E0AtanDown ^ 2)) = q11EdgeS001G002082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E0AtanDown ^ 2) 5 q11EdgeS001G002082E0AtanP5 q11EdgeS001G002082E0AtanP6 q11EdgeS001G002082E0AtanP5_exact hBridge19
def q11EdgeS001G002082E0AtanSeries : QI := ⟨((4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199 : Rat) / (45045 * 2 ^ 520)), ((4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G002082E0AtanShifted : QI := ⟨((4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199 : Rat) / (45045 * 2 ^ 520)), ((4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G002082E0AtanPositive : QI := ⟨((4540786569234913342034722623507838543534035951983556089487194605907632854598482964429941103632352070971082240378222866383305957821872812292658852526938497533285893095599124307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4540786569237595439752218341899638335406204999977770193213198942442846763722482397098447387989003131885774521643542539123734629919634840446384507345820811917116793149785624749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G002082E0AtanValue : QI := ⟨((846499100983 : Rat) / 549755813888), ((105812387623 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_972c895f3fd69d7b : q11EdgeS001G002082E0AtanSeries.lo = N3.frac (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71872bf5725a8adf : q11EdgeS001G002082E0AtanSeries.hi = N3.frac (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanSeries_exact : atser q11EdgeS001G002082E0AtanRatio = q11EdgeS001G002082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082E0AtanRatio q11EdgeS001G002082E0AtanDown q11EdgeS001G002082E0AtanUp q11EdgeS001G002082E0AtanH0 q11EdgeS001G002082E0AtanP6 q11EdgeS001G002082E0AtanSeries
    q11EdgeS001G002082E0AtanDown_exact q11EdgeS001G002082E0AtanUp_exact q11EdgeS001G002082E0AtanH0_exact q11EdgeS001G002082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E0AtanDown = N3.frac (34121571721) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082E0AtanUp = N3.frac (17060785861) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G002082E0AtanH0 = N3.frac (8944625127645472955181215087778744061398100249651450559690469498381658114016672438909838110755562391234712056186249452236693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d075e3909ad22fc5
  have hBridge7 : q11EdgeS001G002082E0AtanP6 = N3.frac (2490854337227691184090597575137328125364782740865543305292662251603521236866005765887034632364978096365487650310607578783075041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_99532f888cfd55ab
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34121571721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34121571721 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34121571721 : Int) * (8944625127645472955181215087778744061398100249651450559690469498381658114016672438909838110755562391234712056186249452236693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (305204667810413785301181649169569726070298105201629975524163946549192640768321484014026032148645063632205489169942492418491284067358653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanH0) = N3.frac (305204667810413785301181649169569726070298105201629975524163946549192640768321484014026032148645063632205489169942492418491284067358653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34121571721 : Int) * (2490854337227691184090597575137328125364782740865543305292662251603521236866005765887034632364978096365487650310607578783075041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (84991864914278585045186739321797028053944913580026593509174973913118897139870045007513987392252467963729036289213164426532852912406515561 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanP6) = N3.frac (84991864914278585045186739321797028053944913580026593509174973913118897139870045007513987392252467963729036289213164426532852912406515561) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (84991864914278585045186739321797028053944913580026593509174973913118897139870045007513987392252467963729036289213164426532852912406515561 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (84991864914278585045186739321797028053944913580026593509174973913118897139870045007513987392252467963729036289213164426532852912406515561 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanP6) / (13 : Rat)) = N3.frac (84991864914278585045186739321797028053944913580026593509174973913118897139870045007513987392252467963729036289213164426532852912406515561) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((305204667810413785301181649169569726070298105201629975524163946549192640768321484014026032148645063632205489169942492418491284067358653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (84991864914278585045186739321797028053944913580026593509174973913118897139870045007513987392252467963729036289213164426532852912406515561 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanH0) - ((q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanP6) / (13 : Rat))) = N3.frac (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((305204667810413785301181649169569726070298105201629975524163946549192640768321484014026032148645063632205489169942492418491284067358653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (84991864914278585045186739321797028053944913580026593509174973913118897139870045007513987392252467963729036289213164426532852912406515561 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4796607441377896498114306165895531045279072127416927115794820230030109918244508685377583425675391347783764834792582642093569935519309661542166459886506496250929 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanH0) + ((q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanP6) / (13 : Rat))) = N3.frac (4796607441377896498114306165895531045279072127416927115794820230030109918244508685377583425675391347783764834792582642093569935519309661542166459886506496250929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17060785861 : Int) * 1099511627776 - (34121571721 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G002082E0AtanUp - q11EdgeS001G002082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4796607441377896498114306165895531045279072127416927115794820230030109918244508685377583425675391347783764834792582642093569935519309661542166459886506496250929 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanH0) + ((q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G002082E0AtanUp - q11EdgeS001G002082E0AtanDown)) = N3.frac (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082E0AtanSeries.lo = N3.frac (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_972c895f3fd69d7b
  have hBridge52 : q11EdgeS001G002082E0AtanSeries.hi = N3.frac (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71872bf5725a8adf
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanH0) - ((q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanP6) / (13 : Rat))) = q11EdgeS001G002082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanH0) + ((q11EdgeS001G002082E0AtanDown * q11EdgeS001G002082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G002082E0AtanUp - q11EdgeS001G002082E0AtanDown)) = q11EdgeS001G002082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c84f0a80a39807e4 : q11EdgeS001G002082E0AtanShifted.lo = N3.frac (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ff24f45f58ec759 : q11EdgeS001G002082E0AtanShifted.hi = N3.frac (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanShifted_exact : atanS q11EdgeS001G002082E0AtanReduced = q11EdgeS001G002082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082E0AtanReduced q11EdgeS001G002082E0AtanRatio q11EdgeS001G002082E0AtanIndex q11EdgeS001G002082E0AtanSeries q11EdgeS001G002082E0AtanShifted
    q11EdgeS001G002082E0AtanIndex_exact q11EdgeS001G002082E0AtanRatio_exact q11EdgeS001G002082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E0AtanSeries.lo = N3.frac (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_972c895f3fd69d7b
  have hBridge5 : q11EdgeS001G002082E0AtanSeries.hi = N3.frac (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71872bf5725a8adf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082E0AtanSeries.lo) = N3.frac (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082E0AtanSeries.hi) = N3.frac (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082E0AtanShifted.lo = N3.frac (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c84f0a80a39807e4
  have hBridge17 : q11EdgeS001G002082E0AtanShifted.hi = N3.frac (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ff24f45f58ec759
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082E0AtanSeries.lo) = q11EdgeS001G002082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082E0AtanSeries.hi) = q11EdgeS001G002082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6e59a927dcab6bec : q11EdgeS001G002082E0AtanPositive.lo = N3.frac (4540786569234913342034722623507838543534035951983556089487194605907632854598482964429941103632352070971082240378222866383305957821872812292658852526938497533285893095599124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18ad6c512ee3e037 : q11EdgeS001G002082E0AtanPositive.hi = N3.frac (4540786569237595439752218341899638335406204999977770193213198942442846763722482397098447387989003131885774521643542539123734629919634840446384507345820811917116793149785624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E0AtanPositive_exact : atanP q11EdgeS001G002082E0AtanMagnitude = q11EdgeS001G002082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082E0AtanMagnitude q11EdgeS001G002082E0AtanReduced q11EdgeS001G002082E0AtanShifted q11EdgeS001G002082E0AtanPositive
    q11EdgeS001G002082E0AtanReduced_exact q11EdgeS001G002082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E0AtanMagnitude = N3.frac (3007800361006663448209) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (1 : Int) * 93342237725000000000 < (3007800361006663448209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2914458123281663448208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082E0AtanShifted.lo = N3.frac (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c84f0a80a39807e4
  have hBridge24 : q11EdgeS001G002082E0AtanShifted.hi = N3.frac (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ff24f45f58ec759
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4796607441518515661563290035958115092495105303659372719131163855520560643490833555352719768033710536196259830633477046205933696847635115606640000698128337228849 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4540786569234913342034722623507838543534035951983556089487194605907632854598482964429941103632352070971082240378222866383305957821872812292658852526938497533285893095599124307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082E0AtanShifted.hi) = N3.frac (4540786569234913342034722623507838543534035951983556089487194605907632854598482964429941103632352070971082240378222866383305957821872812292658852526938497533285893095599124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4796607441377896497525312542039580450915928023916873711380981978920525625225926116159669468496091935881692902164273039104927714035062432066293789203529343413199 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4540786569237595439752218341899638335406204999977770193213198942442846763722482397098447387989003131885774521643542539123734629919634840446384507345820811917116793149785624749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082E0AtanShifted.lo) = N3.frac (4540786569237595439752218341899638335406204999977770193213198942442846763722482397098447387989003131885774521643542539123734629919634840446384507345820811917116793149785624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082E0AtanPositive.lo = N3.frac (4540786569234913342034722623507838543534035951983556089487194605907632854598482964429941103632352070971082240378222866383305957821872812292658852526938497533285893095599124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e59a927dcab6bec
  have hBridge46 : q11EdgeS001G002082E0AtanPositive.hi = N3.frac (4540786569237595439752218341899638335406204999977770193213198942442846763722482397098447387989003131885774521643542539123734629919634840446384507345820811917116793149785624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18ad6c512ee3e037
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4540786569234913342034722623507838543534035951983556089487194605907632854598482964429941103632352070971082240378222866383305957821872812292658852526938497533285893095599124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4540786569234913342034722623507838543534035951983556089487194605907632854598482964429941103632352070971082240378222866383305957821872812292658852526938497533285893095599124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082E0AtanShifted.hi) = q11EdgeS001G002082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4540786569237595439752218341899638335406204999977770193213198942442846763722482397098447387989003131885774521643542539123734629919634840446384507345820811917116793149785624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4540786569237595439752218341899638335406204999977770193213198942442846763722482397098447387989003131885774521643542539123734629919634840446384507345820811917116793149785624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082E0AtanShifted.lo) = q11EdgeS001G002082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082E0AtanValue_exact : atanI q11EdgeS001G002082E0AtanArgument = q11EdgeS001G002082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082E0AtanArgument q11EdgeS001G002082E0AtanMagnitude q11EdgeS001G002082E0AtanPositive q11EdgeS001G002082E0AtanValue
    q11EdgeS001G002082E0AtanMagnitude_exact q11EdgeS001G002082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E0AtanArgument = N3.frac (3007800361006663448209) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (0 : Int) * 93342237725000000000 ≤ (3007800361006663448209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007800361006663448209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082E0AtanPositive.lo = N3.frac (4540786569234913342034722623507838543534035951983556089487194605907632854598482964429941103632352070971082240378222866383305957821872812292658852526938497533285893095599124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e59a927dcab6bec
  have hBridge10 : q11EdgeS001G002082E0AtanPositive.hi = N3.frac (4540786569237595439752218341899638335406204999977770193213198942442846763722482397098447387989003131885774521643542539123734629919634840446384507345820811917116793149785624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18ad6c512ee3e037
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692998201966 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4540786569234913342034722623507838543534035951983556089487194605907632854598482964429941103632352070971082240378222866383305957821872812292658852526938497533285893095599124307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 223670512996270051024701190787449861988036031492198168241930811649596476218273690538745463765513039279331382034461037736473524637382327109188172013516765120112748749737951232 rfl
  have hInt13 : (4540786569234913342034722623507838543534035951983556089487194605907632854598482964429941103632352070971082240378222866383305957821872812292658852526938497533285893095599124307 : Int) * 1099511627776 < ((1692998201966 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2725327085657364159670181407084534214243936787787998900603566381868210460962697615955592562410894015897902431696057830235730301784805823492555498491752073279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G002082E0AtanPositive.lo) = N3.frac (1692998201966) 1099511627776 := root129_rdn_cert (1692998201966 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692998201968 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4540786569237595439752218341899638335406204999977770193213198942442846763722482397098447387989003131885774521643542539123734629919634840446384507345820811917116793149785624749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 223670541560647363608108684582070257718680229847935863664386783416543979687158507511340355939747632276559880128286151996749880201228865348236450652339300025878453218101428223 rfl
  have hInt17 : (4540786569237595439752218341899638335406204999977770193213198942442846763722482397098447387989003131885774521643542539123734629919634840446384507345820811917116793149785624749 : Int) * 1099511627776 ≤ (1692998201968 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2725327057092986847086773913289913818513292589432261205181110410101262957493812798982997670236659422900673933602232715975453946220959285253507219852929538374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G002082E0AtanPositive.hi) = N3.frac (1692998201968) 1099511627776 := root129_rup_cert (1692998201968 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082E0AtanValue.lo = N3.frac (846499100983) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G002082E0AtanValue.hi = N3.frac (105812387623) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692998201966 : Int) * 549755813888 = (846499100983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082E0AtanPositive.lo) = q11EdgeS001G002082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692998201968 : Int) * 68719476736 = (105812387623 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082E0AtanPositive.hi) = q11EdgeS001G002082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082E0 : EV := ⟨⟨((-197506574007 : Rat) / 1099511627776), ((-197506573743 : Rat) / 1099511627776)⟩, ⟨((1929607784943 : Rat) / 2199023255552), ((964803892581 : Rat) / 1099511627776)⟩, ⟨((846499100983 : Rat) / 549755813888), ((105812387623 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G002082E0AtU_exact : edge q11EdgeS001G002082E0U q11EdgeS001G002082Y = q11EdgeS001G002082E0 := by
  refine q11Edge082_exact q11EdgeS001G002082E0U q11EdgeS001G002082Y q11EdgeS001G002082E0LogArgument q11EdgeS001G002082E0AtanArgument q11EdgeS001G002082E0LogValue q11EdgeS001G002082E0AtanValue q11EdgeS001G002082E0
    q11EdgeS001G002082E0LogArgument_exact q11EdgeS001G002082E0AtanArgument_exact q11EdgeS001G002082E0LogValue_exact q11EdgeS001G002082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E0U = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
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
  have hInt18 : (0 : Int) * 1251329154416355205000 ≤ (3007800361006663448209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007800361006663448209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082E0LogValue.lo = N3.frac (1929607784943) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G002082E0LogValue.hi = N3.frac (964803892581) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1929607784943 : Int) * (2199023255552 : Int) = (1929607784943 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.lo) = N3.frac (1929607784943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (964803892581 : Int) * (1099511627776 : Int) = (964803892581 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.hi) = N3.frac (964803892581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082E0AtanValue.lo = N3.frac (846499100983) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G002082E0AtanValue.hi = N3.frac (105812387623) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1929607784943 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269415470609 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.lo) - (1 : Rat)) = N3.frac (-269415470609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007800361006663448209 : Int) * (-269415470609 : Int) * (2751701910911784741373120348160000 : Int) = (-810347949758530325884106433189281 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.lo) - (1 : Rat))) = N3.frac (-810347949758530325884106433189281) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149767117899831829197750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (846499100983 : Int) * (2149767117899831829197750272 : Int) = (246919125993606147448984375 : Int) * 250265830883271041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082E0AtanValue.lo) = N3.frac (246919125993606147448984375) (2149767117899831829197750272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149767117899831829197750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-810347949758530325884106433189281 : Int) * 2149767117899831829197750272 + (246919125993606147448984375 : Int) * 2751701910911784741373120348160000) * (2751701910911784741373120348160000 : Int) = (-494291468486714457149406433189281 : Int) * 2751701910911784741373120348160000 * 2149767117899831829197750272 := rfl
  have hBridge57 : ((q11EdgeS001G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082E0AtanValue.lo)) = N3.frac (-494291468486714457149406433189281) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((964803892581 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134707735195 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.hi) - (1 : Rat)) = N3.frac (-134707735195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (275170191091178474137312034816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007800361006663448209 : Int) * (-134707735195 : Int) * (275170191091178474137312034816000 : Int) = (-81034794909982204682364713803151 : Int) * 1251329154416355205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.hi) - (1 : Rat))) = N3.frac (-81034794909982204682364713803151) (275170191091178474137312034816000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268720889737478978649718784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (105812387623 : Int) * (268720889737478978649718784 : Int) = (30864890749237230242734375 : Int) * 250265830883271041 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082E0AtanValue.hi) = N3.frac (30864890749237230242734375) (268720889737478978649718784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (275170191091178474137312034816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268720889737478978649718784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (275170191091178474137312034816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-81034794909982204682364713803151 : Int) * 268720889737478978649718784 + (30864890749237230242734375 : Int) * 275170191091178474137312034816000) * (275170191091178474137312034816000 : Int) = (-49429146782763280913804713803151 : Int) * 275170191091178474137312034816000 * 268720889737478978649718784 := rfl
  have hBridge77 : ((q11EdgeS001G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082E0AtanValue.hi)) = N3.frac (-49429146782763280913804713803151) (275170191091178474137312034816000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751701910911784741373120348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-197506574007 : Int) * 2751701910911784741373120348160000 ≤ (-494291468486714457149406433189281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1084913660007480656228102852050944 rfl
  have hInt80 : (-494291468486714457149406433189281 : Int) * 1099511627776 < ((-197506574007 : Int)+1) * 2751701910911784741373120348160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1666788250904304085145017496109055 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082E0AtanValue.lo))) = N3.frac (-197506574007) 1099511627776 := root129_rdn_cert (-197506574007 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (275170191091178474137312034816000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-197506573743 : Int)-1) * 275170191091178474137312034816000 < (-49429146782763280913804713803151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205524673246642563240627823181823 rfl
  have hInt84 : (-49429146782763280913804713803151 : Int) * 1099511627776 ≤ (-197506573743 : Int) * 275170191091178474137312034816000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69645517844535910896684211634176 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082E0AtanValue.hi))) = N3.frac (-197506573743) 1099511627776 := root129_rup_cert (-197506573743 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082E0.g.lo = N3.frac (-197506574007) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-197506574007 : Int) * 1099511627776 = (-197506574007 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082E0AtanValue.lo))) = q11EdgeS001G002082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082E0.g.hi = N3.frac (-197506573743) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-197506573743 : Int) * 1099511627776 = (-197506573743 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082E0AtanValue.hi))) = q11EdgeS001G002082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082E0.l.lo = N3.frac (1929607784943) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1929607784943 : Int) * 2199023255552 = (1929607784943 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.lo) = q11EdgeS001G002082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082E0.l.hi = N3.frac (964803892581) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (964803892581 : Int) * 1099511627776 = (964803892581 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E0LogValue.hi) = q11EdgeS001G002082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082E0.a.lo = N3.frac (846499100983) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (846499100983 : Int) * 549755813888 = (846499100983 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G002082E0AtanValue.lo = q11EdgeS001G002082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082E0.a.hi = N3.frac (105812387623) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (105812387623 : Int) * 68719476736 = (105812387623 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G002082E0AtanValue.hi = q11EdgeS001G002082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082E0_exact : edge (q11EdgeS001G002082X) q11EdgeS001G002082Y = q11EdgeS001G002082E0 := by
  rw [q11EdgeS001G002082E0U_exact]
  exact q11EdgeS001G002082E0AtU_exact

end Li2Lean.P0.Q11Data
end
