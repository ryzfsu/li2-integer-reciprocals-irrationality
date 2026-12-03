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
def q11EdgeS001G002082P04U : Rat := ((2069303495194397044459 : Rat) / 1251329154416355205000)
def q11EdgeS001G002082P04LogArgument : Rat := ((4290729728567258405246773379304394422602681 : Rat) / 1565824652692350529045644796730592025000000)
def q11EdgeS001G002082P04AtanArgument : Rat := ((2069303495194397044459 : Rat) / 93342237725000000000)
theorem q11EdgeS001G002082P04U_exact : q11EdgeS001G002082X - pinnedEdge 4 = q11EdgeS001G002082P04U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 32 - (24 : Int) * 1251329154416355205000) * (1251329154416355205000 : Int) = (2069303495194397044459 : Int) * 1251329154416355205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G002082X - pinnedEdge 4) = N3.frac (2069303495194397044459) (1251329154416355205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082P04U = N3.frac (2069303495194397044459) (1251329154416355205000) := rfl
  have hInt9 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2069303495194397044459 : Int) * 1251329154416355205000 = (2069303495194397044459 : Int) * 1251329154416355205000 := rfl
  have hBridge12 : (q11EdgeS001G002082X - pinnedEdge 4) = q11EdgeS001G002082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082P04LogArgument_exact : q11EdgeS001G002082P04U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082P04LogArgument := by
  have hBridge1 : q11EdgeS001G002082P04U = N3.frac (2069303495194397044459) (1251329154416355205000) := rfl
  have hInt2 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2069303495194397044459 : Int) * (2069303495194397044459 : Int) * (1565824652692350529045644796730592025000000 : Int) = (4282016955223747992071148379304394422602681 : Int) * 1251329154416355205000 * 1251329154416355205000 := rfl
  have hBridge6 : (q11EdgeS001G002082P04U * q11EdgeS001G002082P04U) = N3.frac (4282016955223747992071148379304394422602681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04U ^ 2) = (q11EdgeS001G002082P04U * q11EdgeS001G002082P04U) := pow_two q11EdgeS001G002082P04U
  have hBridge8 : (q11EdgeS001G002082P04U ^ 2) = N3.frac (4282016955223747992071148379304394422602681) (1565824652692350529045644796730592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4282016955223747992071148379304394422602681 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 1565824652692350529045644796730592025000000) * (1565824652692350529045644796730592025000000 : Int) = (4290729728567258405246773379304394422602681 : Int) * 1565824652692350529045644796730592025000000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082P04U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (4290729728567258405246773379304394422602681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082P04LogArgument = N3.frac (4290729728567258405246773379304394422602681) (1565824652692350529045644796730592025000000) := rfl
  have hInt23 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4290729728567258405246773379304394422602681 : Int) * 1565824652692350529045644796730592025000000 = (4290729728567258405246773379304394422602681 : Int) * 1565824652692350529045644796730592025000000 := rfl
  have hBridge26 : ((q11EdgeS001G002082P04U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082P04AtanArgument_exact : q11EdgeS001G002082P04U / q11EdgeS001G002082Y = q11EdgeS001G002082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G002082P04U = N3.frac (2069303495194397044459) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2069303495194397044459 : Int) * 250265830883271041 * (93342237725000000000 : Int) = (2069303495194397044459 : Int) * 1251329154416355205000 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082P04U / q11EdgeS001G002082Y) = N3.frac (2069303495194397044459) (93342237725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082P04AtanArgument = N3.frac (2069303495194397044459) (93342237725000000000) := rfl
  have hInt10 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2069303495194397044459 : Int) * 93342237725000000000 = (2069303495194397044459 : Int) * 93342237725000000000 := rfl
  have hBridge13 : (q11EdgeS001G002082P04U / q11EdgeS001G002082Y) = q11EdgeS001G002082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082P04LogK : Int := 2
def q11EdgeS001G002082P04LogDown : Rat := ((753230449541 : Rat) / 1099511627776)
def q11EdgeS001G002082P04LogUp : Rat := ((376615224771 : Rat) / 549755813888)
def q11EdgeS001G002082P04LogY : Rat := ((-346281178235 : Rat) / 1852742077317)
theorem q11EdgeS001G002082P04LogK_exact : logRed q11EdgeS001G002082P04LogArgument = q11EdgeS001G002082P04LogK := by
  have hBridge1 : q11EdgeS001G002082P04LogArgument = N3.frac (4290729728567258405246773379304394422602681) (1565824652692350529045644796730592025000000) := rfl
  have hInt2 : (1565824652692350529045644796730592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-291825441371367351073356036151865706292279 : Int) * 4290729728567258405246773379304394422602681 + (799670700478111378721285636691376894130307 : Int) * 1565824652692350529045644796730592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082P04LogArgument.num = (4290729728567258405246773379304394422602681 : Int) ∧ q11EdgeS001G002082P04LogArgument.den = (1565824652692350529045644796730592025000000 : Nat) := N3.canonical hInt2 (-291825441371367351073356036151865706292279) (799670700478111378721285636691376894130307) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4290729728567258405246773379304394422602681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4290729728567258405246773379304394422602681 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4290729728567258405246773379304394422602681 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (4290729728567258405246773379304394422602681 : Int) * 1 * (3131649305384701058091289593461184050000000 : Int) = (4290729728567258405246773379304394422602681 : Int) * 1565824652692350529045644796730592025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082P04LogArgument / pow2z (1 : Int)) = N3.frac (4290729728567258405246773379304394422602681) (3131649305384701058091289593461184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3131649305384701058091289593461184050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3131649305384701058091289593461184049999999 rfl
  have hInt41 : (4 : Int) * 3131649305384701058091289593461184050000000 < (4290729728567258405246773379304394422602681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345591964162970983375161764068447067808042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G002082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G002082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4290729728567258405246773379304394422602681 : Int) - (Nat.log2 1565824652692350529045644796730592025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G002082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G002082P04LogDown_exact : rdn (q11EdgeS001G002082P04LogArgument / pow2z q11EdgeS001G002082P04LogK) = q11EdgeS001G002082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G002082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P04LogArgument = N3.frac (4290729728567258405246773379304394422602681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6263298610769402116182579186922368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4290729728567258405246773379304394422602681 : Int) * 1 * (6263298610769402116182579186922368100000000 : Int) = (4290729728567258405246773379304394422602681 : Int) * 1565824652692350529045644796730592025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P04LogArgument / pow2z q11EdgeS001G002082P04LogK) = N3.frac (4290729728567258405246773379304394422602681) (6263298610769402116182579186922368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6263298610769402116182579186922368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753230449541 : Int) * 6263298610769402116182579186922368100000000 ≤ (4290729728567258405246773379304394422602681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4503397590496825452393389954531390711667456 rfl
  have hInt18 : (4290729728567258405246773379304394422602681 : Int) * 1099511627776 < ((753230449541 : Int)+1) * 6263298610769402116182579186922368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1759901020272576663789189232390977388332543 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082P04LogArgument / pow2z q11EdgeS001G002082P04LogK)) = N3.frac (753230449541) 1099511627776 := root129_rdn_cert (753230449541 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P04LogDown = N3.frac (753230449541) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753230449541 : Int) * 1099511627776 = (753230449541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082P04LogArgument / pow2z q11EdgeS001G002082P04LogK)) = q11EdgeS001G002082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P04LogUp_exact : rup (q11EdgeS001G002082P04LogArgument / pow2z q11EdgeS001G002082P04LogK) = q11EdgeS001G002082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G002082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P04LogArgument = N3.frac (4290729728567258405246773379304394422602681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6263298610769402116182579186922368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4290729728567258405246773379304394422602681 : Int) * 1 * (6263298610769402116182579186922368100000000 : Int) = (4290729728567258405246773379304394422602681 : Int) * 1565824652692350529045644796730592025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P04LogArgument / pow2z q11EdgeS001G002082P04LogK) = N3.frac (4290729728567258405246773379304394422602681) (6263298610769402116182579186922368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6263298610769402116182579186922368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753230449542 : Int)-1) * 6263298610769402116182579186922368100000000 < (4290729728567258405246773379304394422602681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4503397590496825452393389954531390711667455 rfl
  have hInt18 : (4290729728567258405246773379304394422602681 : Int) * 1099511627776 ≤ (753230449542 : Int) * 6263298610769402116182579186922368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1759901020272576663789189232390977388332544 rfl
  have hBridge19 : (rup (q11EdgeS001G002082P04LogArgument / pow2z q11EdgeS001G002082P04LogK)) = N3.frac (753230449542) 1099511627776 := root129_rup_cert (753230449542 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P04LogUp = N3.frac (376615224771) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753230449542 : Int) * 549755813888 = (376615224771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082P04LogArgument / pow2z q11EdgeS001G002082P04LogK)) = q11EdgeS001G002082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P04LogY_exact : logCoordinate q11EdgeS001G002082P04LogDown = q11EdgeS001G002082P04LogY := by
  have hBridge1 : q11EdgeS001G002082P04LogDown = N3.frac (753230449541) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753230449541 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346281178235 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082P04LogDown - (1 : Rat)) = N3.frac (-346281178235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753230449541 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852742077317 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082P04LogDown + (1 : Rat)) = N3.frac (1852742077317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346281178235 : Int) * 1099511627776 * (1852742077317 : Int) = (-346281178235 : Int) * 1099511627776 * (1852742077317 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082P04LogDown - (1 : Rat)) / (q11EdgeS001G002082P04LogDown + (1 : Rat))) = N3.frac (-346281178235) (1852742077317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082P04LogDown = ((q11EdgeS001G002082P04LogDown - (1 : Rat)) / (q11EdgeS001G002082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082P04LogDown = N3.frac (-346281178235) (1852742077317) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt23 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346281178235 : Int) * 1852742077317 = (-346281178235 : Int) * 1852742077317 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082P04LogDown = q11EdgeS001G002082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082P04LogH0 : Rat := ((37134328864447279221375975364067049999536834241965727149615766711395197089946703069989718406140409833768152199068281859324348 : Rat) / 36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573)
def q11EdgeS001G002082P04LogH1 : Rat := ((3640208708603160622624895158858027568500340102994308225400563860589409821216302827958353615505812079 : Rat) / 10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357)
def q11EdgeS001G002082P04LogH2 : Rat := ((3194326234478999463577748422846046425604753142931802818370867679162394625888 : Rat) / 15572219559729803950770180567554030793368815675853409423692173495689978205065)
def q11EdgeS001G002082P04LogH3 : Rat := ((133236404943110200054685213231431691729281266825031 : Rat) / 907299318018551485396941478861513695579189827320317)
def q11EdgeS001G002082P04LogH4 : Rat := ((4315375682807601667171156 : Rat) / 37759185255670036465103379)
def q11EdgeS001G002082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P04LogP1 : Rat := ((119910654399819837715225 : Rat) / 3432653205060912405918489)
def q11EdgeS001G002082P04LogP2 : Rat := ((14378565038593032605068893644928855348196800625 : Rat) / 11783108026214954355804434790409268773755712043121)
def q11EdgeS001G002082P04LogP3 : Rat := ((1724143143108061319825208937241895004119866362758222386223054852015625 : Rat) / 40447323531765724547455014461179300761996923833385479022577074014779164169)
def q11EdgeS001G002082P04LogP4 : Rat := ((206743132569049857207626999159303649394328622208093342150853861356269254730080715486000390625 : Rat) / 138841634757451277466251995905609464974335301919877230578188581870498529370010010213184116163420641)
def q11EdgeS001G002082P04LogP5 : Rat := ((24790704319023474248867929402574936865457591587949967844087802131978754232905197409544263060877250445098457509765625 : Rat) / 476595182546061703240606656330565589217848471849606587141896135196514796491552808786911957942148898585814994940775666131449)
def q11EdgeS001G002082P04LogP6 : Rat := ((2972669577926544816212005144218227301457313261365183582167171638138108947556626826085278986544262233119906032070581660570212368125244140625 : Rat) / 1635985980883329324974669399241780822135225792314810406162788318846758095479049407702043217165388408989214927539801865472220468421746705534253460561)
theorem q11EdgeS001G002082P04LogH6_exact : hsum (q11EdgeS001G002082P04LogY ^ 2) 6 0 = q11EdgeS001G002082P04LogH6 := by
  have hBridge1 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt2 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge6 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge8 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082P04LogH5_exact : hsum (q11EdgeS001G002082P04LogY ^ 2) 5 1 = q11EdgeS001G002082P04LogH5 := by
  have hBridge1 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt2 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge6 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge8 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119910654399819837715225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3432653205060912405918489 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH6)) = q11EdgeS001G002082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P04LogY ^ 2) 5 0 q11EdgeS001G002082P04LogH6 q11EdgeS001G002082P04LogH5 q11EdgeS001G002082P04LogH6_exact hBridge32
theorem q11EdgeS001G002082P04LogH4_exact : hsum (q11EdgeS001G002082P04LogY ^ 2) 4 2 = q11EdgeS001G002082P04LogH4 := by
  have hBridge1 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt2 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge6 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge8 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P04LogH4 = N3.frac (4315375682807601667171156) (37759185255670036465103379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37759185255670036465103379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119910654399819837715225 : Int) * (1 : Int) * (37759185255670036465103379 : Int) = (119910654399819837715225 : Int) * 3432653205060912405918489 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH5) = N3.frac (119910654399819837715225) (37759185255670036465103379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37759185255670036465103379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37759185255670036465103379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37759185255670036465103379 + (119910654399819837715225 : Int) * 9) * (37759185255670036465103379 : Int) = (4315375682807601667171156 : Int) * 9 * 37759185255670036465103379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH5)) = N3.frac (4315375682807601667171156) (37759185255670036465103379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37759185255670036465103379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37759185255670036465103379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4315375682807601667171156 : Int) * 37759185255670036465103379 = (4315375682807601667171156 : Int) * 37759185255670036465103379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH5)) = q11EdgeS001G002082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P04LogY ^ 2) 4 1 q11EdgeS001G002082P04LogH5 q11EdgeS001G002082P04LogH4 q11EdgeS001G002082P04LogH5_exact hBridge32
theorem q11EdgeS001G002082P04LogH3_exact : hsum (q11EdgeS001G002082P04LogY ^ 2) 3 3 = q11EdgeS001G002082P04LogH3 := by
  have hBridge1 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt2 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge6 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge8 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P04LogH3 = N3.frac (133236404943110200054685213231431691729281266825031) (907299318018551485396941478861513695579189827320317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P04LogH4 = N3.frac (4315375682807601667171156) (37759185255670036465103379) := rfl
  have hInt19 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37759185255670036465103379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129614188288364497913848782694501956511312832474331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119910654399819837715225 : Int) * (4315375682807601667171156 : Int) * (129614188288364497913848782694501956511312832474331 : Int) = (517459522106528877262347219561390745424062050100 : Int) * 3432653205060912405918489 * 37759185255670036465103379 := rfl
  have hBridge23 : ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH4) = N3.frac (517459522106528877262347219561390745424062050100) (129614188288364497913848782694501956511312832474331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129614188288364497913848782694501956511312832474331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (907299318018551485396941478861513695579189827320317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129614188288364497913848782694501956511312832474331 + (517459522106528877262347219561390745424062050100 : Int) * 7) * (907299318018551485396941478861513695579189827320317 : Int) = (133236404943110200054685213231431691729281266825031 : Int) * 7 * 129614188288364497913848782694501956511312832474331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH4)) = N3.frac (133236404943110200054685213231431691729281266825031) (907299318018551485396941478861513695579189827320317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (907299318018551485396941478861513695579189827320317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (907299318018551485396941478861513695579189827320317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133236404943110200054685213231431691729281266825031 : Int) * 907299318018551485396941478861513695579189827320317 = (133236404943110200054685213231431691729281266825031 : Int) * 907299318018551485396941478861513695579189827320317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH4)) = q11EdgeS001G002082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P04LogY ^ 2) 3 2 q11EdgeS001G002082P04LogH4 q11EdgeS001G002082P04LogH3 q11EdgeS001G002082P04LogH4_exact hBridge32
theorem q11EdgeS001G002082P04LogH2_exact : hsum (q11EdgeS001G002082P04LogY ^ 2) 2 4 = q11EdgeS001G002082P04LogH2 := by
  have hBridge1 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt2 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge6 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge8 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P04LogH2 = N3.frac (3194326234478999463577748422846046425604753142931802818370867679162394625888) (15572219559729803950770180567554030793368815675853409423692173495689978205065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P04LogH3 = N3.frac (133236404943110200054685213231431691729281266825031) (907299318018551485396941478861513695579189827320317) := rfl
  have hInt19 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (907299318018551485396941478861513695579189827320317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3114443911945960790154036113510806158673763135170681884738434699137995641013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119910654399819837715225 : Int) * (133236404943110200054685213231431691729281266825031 : Int) * (3114443911945960790154036113510806158673763135170681884738434699137995641013 : Int) = (15976464506607734684742461867048053386198001552224186726486596004879796975 : Int) * 3432653205060912405918489 * 907299318018551485396941478861513695579189827320317 := rfl
  have hBridge23 : ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH3) = N3.frac (15976464506607734684742461867048053386198001552224186726486596004879796975) (3114443911945960790154036113510806158673763135170681884738434699137995641013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3114443911945960790154036113510806158673763135170681884738434699137995641013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15572219559729803950770180567554030793368815675853409423692173495689978205065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3114443911945960790154036113510806158673763135170681884738434699137995641013 + (15976464506607734684742461867048053386198001552224186726486596004879796975 : Int) * 5) * (15572219559729803950770180567554030793368815675853409423692173495689978205065 : Int) = (3194326234478999463577748422846046425604753142931802818370867679162394625888 : Int) * 5 * 3114443911945960790154036113510806158673763135170681884738434699137995641013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH3)) = N3.frac (3194326234478999463577748422846046425604753142931802818370867679162394625888) (15572219559729803950770180567554030793368815675853409423692173495689978205065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15572219559729803950770180567554030793368815675853409423692173495689978205065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15572219559729803950770180567554030793368815675853409423692173495689978205065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3194326234478999463577748422846046425604753142931802818370867679162394625888 : Int) * 15572219559729803950770180567554030793368815675853409423692173495689978205065 = (3194326234478999463577748422846046425604753142931802818370867679162394625888 : Int) * 15572219559729803950770180567554030793368815675853409423692173495689978205065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH3)) = q11EdgeS001G002082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P04LogY ^ 2) 2 3 q11EdgeS001G002082P04LogH3 q11EdgeS001G002082P04LogH2 q11EdgeS001G002082P04LogH3_exact hBridge32
theorem q11EdgeS001G002082P04LogH1_exact : hsum (q11EdgeS001G002082P04LogY ^ 2) 1 5 = q11EdgeS001G002082P04LogH1 := by
  have hBridge1 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt2 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge6 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge8 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P04LogH1 = N3.frac (3640208708603160622624895158858027568500340102994308225400563860589409821216302827958353615505812079) (10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P04LogH2 = N3.frac (3194326234478999463577748422846046425604753142931802818370867679162394625888) (15572219559729803950770180567554030793368815675853409423692173495689978205065) := rfl
  have hInt19 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15572219559729803950770180567554030793368815675853409423692173495689978205065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119910654399819837715225 : Int) * (3194326234478999463577748422846046425604753142931802818370867679162394625888 : Int) * (10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 : Int) = (76606749828577834324427263947384634159067353717459307227056925913280900719379232486627967311348960 : Int) * 3432653205060912405918489 * 15572219559729803950770180567554030793368815675853409423692173495689978205065 := rfl
  have hBridge23 : ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH2) = N3.frac (76606749828577834324427263947384634159067353717459307227056925913280900719379232486627967311348960) (10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 + (76606749828577834324427263947384634159067353717459307227056925913280900719379232486627967311348960 : Int) * 3) * (10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 : Int) = (3640208708603160622624895158858027568500340102994308225400563860589409821216302827958353615505812079 : Int) * 3 * 10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH2)) = N3.frac (3640208708603160622624895158858027568500340102994308225400563860589409821216302827958353615505812079) (10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3640208708603160622624895158858027568500340102994308225400563860589409821216302827958353615505812079 : Int) * 10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 = (3640208708603160622624895158858027568500340102994308225400563860589409821216302827958353615505812079 : Int) * 10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH2)) = q11EdgeS001G002082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P04LogY ^ 2) 1 4 q11EdgeS001G002082P04LogH2 q11EdgeS001G002082P04LogH1 q11EdgeS001G002082P04LogH2_exact hBridge32
theorem q11EdgeS001G002082P04LogH0_exact : hsum (q11EdgeS001G002082P04LogY ^ 2) 0 6 = q11EdgeS001G002082P04LogH0 := by
  have hBridge1 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt2 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge6 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge8 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P04LogH0 = N3.frac (37134328864447279221375975364067049999536834241965727149615766711395197089946703069989718406140409833768152199068281859324348) (36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P04LogH1 = N3.frac (3640208708603160622624895158858027568500340102994308225400563860589409821216302827958353615505812079) (10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357) := rfl
  have hInt19 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119910654399819837715225 : Int) * (3640208708603160622624895158858027568500340102994308225400563860589409821216302827958353615505812079 : Int) * (36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 : Int) = (436499808400528071849262826613499629762501909546019939689764301263557760097136793397497644594944642660397588628555567202775 : Int) * 3432653205060912405918489 * 10690805876323748364901403684731928803023818247830546754520520804028386761490770786415176944583389357 := rfl
  have hBridge23 : ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH1) = N3.frac (436499808400528071849262826613499629762501909546019939689764301263557760097136793397497644594944642660397588628555567202775) (36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 + (436499808400528071849262826613499629762501909546019939689764301263557760097136793397497644594944642660397588628555567202775 : Int) * 1) * (36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 : Int) = (37134328864447279221375975364067049999536834241965727149615766711395197089946703069989718406140409833768152199068281859324348 : Int) * 1 * 36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH1)) = N3.frac (37134328864447279221375975364067049999536834241965727149615766711395197089946703069989718406140409833768152199068281859324348) (36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37134328864447279221375975364067049999536834241965727149615766711395197089946703069989718406140409833768152199068281859324348 : Int) * 36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 = (37134328864447279221375975364067049999536834241965727149615766711395197089946703069989718406140409833768152199068281859324348 : Int) * 36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P04LogY ^ 2) * q11EdgeS001G002082P04LogH1)) = q11EdgeS001G002082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P04LogY ^ 2) 0 5 q11EdgeS001G002082P04LogH1 q11EdgeS001G002082P04LogH0 q11EdgeS001G002082P04LogH1_exact hBridge32
theorem q11EdgeS001G002082P04LogP0_exact : (q11EdgeS001G002082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P04LogP0 := by
  have hBridge1 : q11EdgeS001G002082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082P04LogP1_exact : (q11EdgeS001G002082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P04LogP1 := by
  have hBridge1 : q11EdgeS001G002082P04LogP1 = N3.frac (119910654399819837715225) (3432653205060912405918489) := rfl
  have hBridge2 : q11EdgeS001G002082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt4 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge8 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge10 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119910654399819837715225 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1 * 3432653205060912405918489 := rfl
  have hBridge15 : (q11EdgeS001G002082P04LogP0 * (q11EdgeS001G002082P04LogY ^ 2)) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119910654399819837715225 : Int) * 3432653205060912405918489 = (119910654399819837715225 : Int) * 3432653205060912405918489 := rfl
  have hBridge19 : (q11EdgeS001G002082P04LogP0 * (q11EdgeS001G002082P04LogY ^ 2)) = q11EdgeS001G002082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P04LogY ^ 2) 0 q11EdgeS001G002082P04LogP0 q11EdgeS001G002082P04LogP1 q11EdgeS001G002082P04LogP0_exact hBridge19
theorem q11EdgeS001G002082P04LogP2_exact : (q11EdgeS001G002082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P04LogP2 := by
  have hBridge1 : q11EdgeS001G002082P04LogP2 = N3.frac (14378565038593032605068893644928855348196800625) (11783108026214954355804434790409268773755712043121) := rfl
  have hBridge2 : q11EdgeS001G002082P04LogP1 = N3.frac (119910654399819837715225) (3432653205060912405918489) := rfl
  have hBridge3 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt4 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge8 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge10 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge9.trans hBridge8
  have hInt11 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11783108026214954355804434790409268773755712043121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119910654399819837715225 : Int) * (119910654399819837715225 : Int) * (11783108026214954355804434790409268773755712043121 : Int) = (14378565038593032605068893644928855348196800625 : Int) * 3432653205060912405918489 * 3432653205060912405918489 := rfl
  have hBridge15 : (q11EdgeS001G002082P04LogP1 * (q11EdgeS001G002082P04LogY ^ 2)) = N3.frac (14378565038593032605068893644928855348196800625) (11783108026214954355804434790409268773755712043121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11783108026214954355804434790409268773755712043121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11783108026214954355804434790409268773755712043121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14378565038593032605068893644928855348196800625 : Int) * 11783108026214954355804434790409268773755712043121 = (14378565038593032605068893644928855348196800625 : Int) * 11783108026214954355804434790409268773755712043121 := rfl
  have hBridge19 : (q11EdgeS001G002082P04LogP1 * (q11EdgeS001G002082P04LogY ^ 2)) = q11EdgeS001G002082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P04LogY ^ 2) 1 q11EdgeS001G002082P04LogP1 q11EdgeS001G002082P04LogP2 q11EdgeS001G002082P04LogP1_exact hBridge19
theorem q11EdgeS001G002082P04LogP3_exact : (q11EdgeS001G002082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P04LogP3 := by
  have hBridge1 : q11EdgeS001G002082P04LogP3 = N3.frac (1724143143108061319825208937241895004119866362758222386223054852015625) (40447323531765724547455014461179300761996923833385479022577074014779164169) := rfl
  have hBridge2 : q11EdgeS001G002082P04LogP2 = N3.frac (14378565038593032605068893644928855348196800625) (11783108026214954355804434790409268773755712043121) := rfl
  have hBridge3 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt4 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge8 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge10 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge9.trans hBridge8
  have hInt11 : (11783108026214954355804434790409268773755712043121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40447323531765724547455014461179300761996923833385479022577074014779164169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14378565038593032605068893644928855348196800625 : Int) * (119910654399819837715225 : Int) * (40447323531765724547455014461179300761996923833385479022577074014779164169 : Int) = (1724143143108061319825208937241895004119866362758222386223054852015625 : Int) * 11783108026214954355804434790409268773755712043121 * 3432653205060912405918489 := rfl
  have hBridge15 : (q11EdgeS001G002082P04LogP2 * (q11EdgeS001G002082P04LogY ^ 2)) = N3.frac (1724143143108061319825208937241895004119866362758222386223054852015625) (40447323531765724547455014461179300761996923833385479022577074014779164169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40447323531765724547455014461179300761996923833385479022577074014779164169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40447323531765724547455014461179300761996923833385479022577074014779164169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1724143143108061319825208937241895004119866362758222386223054852015625 : Int) * 40447323531765724547455014461179300761996923833385479022577074014779164169 = (1724143143108061319825208937241895004119866362758222386223054852015625 : Int) * 40447323531765724547455014461179300761996923833385479022577074014779164169 := rfl
  have hBridge19 : (q11EdgeS001G002082P04LogP2 * (q11EdgeS001G002082P04LogY ^ 2)) = q11EdgeS001G002082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P04LogY ^ 2) 2 q11EdgeS001G002082P04LogP2 q11EdgeS001G002082P04LogP3 q11EdgeS001G002082P04LogP2_exact hBridge19
theorem q11EdgeS001G002082P04LogP4_exact : (q11EdgeS001G002082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P04LogP4 := by
  have hBridge1 : q11EdgeS001G002082P04LogP4 = N3.frac (206743132569049857207626999159303649394328622208093342150853861356269254730080715486000390625) (138841634757451277466251995905609464974335301919877230578188581870498529370010010213184116163420641) := rfl
  have hBridge2 : q11EdgeS001G002082P04LogP3 = N3.frac (1724143143108061319825208937241895004119866362758222386223054852015625) (40447323531765724547455014461179300761996923833385479022577074014779164169) := rfl
  have hBridge3 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt4 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge8 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge10 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge9.trans hBridge8
  have hInt11 : (40447323531765724547455014461179300761996923833385479022577074014779164169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138841634757451277466251995905609464974335301919877230578188581870498529370010010213184116163420641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1724143143108061319825208937241895004119866362758222386223054852015625 : Int) * (119910654399819837715225 : Int) * (138841634757451277466251995905609464974335301919877230578188581870498529370010010213184116163420641 : Int) = (206743132569049857207626999159303649394328622208093342150853861356269254730080715486000390625 : Int) * 40447323531765724547455014461179300761996923833385479022577074014779164169 * 3432653205060912405918489 := rfl
  have hBridge15 : (q11EdgeS001G002082P04LogP3 * (q11EdgeS001G002082P04LogY ^ 2)) = N3.frac (206743132569049857207626999159303649394328622208093342150853861356269254730080715486000390625) (138841634757451277466251995905609464974335301919877230578188581870498529370010010213184116163420641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138841634757451277466251995905609464974335301919877230578188581870498529370010010213184116163420641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138841634757451277466251995905609464974335301919877230578188581870498529370010010213184116163420641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (206743132569049857207626999159303649394328622208093342150853861356269254730080715486000390625 : Int) * 138841634757451277466251995905609464974335301919877230578188581870498529370010010213184116163420641 = (206743132569049857207626999159303649394328622208093342150853861356269254730080715486000390625 : Int) * 138841634757451277466251995905609464974335301919877230578188581870498529370010010213184116163420641 := rfl
  have hBridge19 : (q11EdgeS001G002082P04LogP3 * (q11EdgeS001G002082P04LogY ^ 2)) = q11EdgeS001G002082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P04LogY ^ 2) 3 q11EdgeS001G002082P04LogP3 q11EdgeS001G002082P04LogP4 q11EdgeS001G002082P04LogP3_exact hBridge19
theorem q11EdgeS001G002082P04LogP5_exact : (q11EdgeS001G002082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P04LogP5 := by
  have hBridge1 : q11EdgeS001G002082P04LogP5 = N3.frac (24790704319023474248867929402574936865457591587949967844087802131978754232905197409544263060877250445098457509765625) (476595182546061703240606656330565589217848471849606587141896135196514796491552808786911957942148898585814994940775666131449) := rfl
  have hBridge2 : q11EdgeS001G002082P04LogP4 = N3.frac (206743132569049857207626999159303649394328622208093342150853861356269254730080715486000390625) (138841634757451277466251995905609464974335301919877230578188581870498529370010010213184116163420641) := rfl
  have hBridge3 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt4 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge8 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge10 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge9.trans hBridge8
  have hInt11 : (138841634757451277466251995905609464974335301919877230578188581870498529370010010213184116163420641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (476595182546061703240606656330565589217848471849606587141896135196514796491552808786911957942148898585814994940775666131449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206743132569049857207626999159303649394328622208093342150853861356269254730080715486000390625 : Int) * (119910654399819837715225 : Int) * (476595182546061703240606656330565589217848471849606587141896135196514796491552808786911957942148898585814994940775666131449 : Int) = (24790704319023474248867929402574936865457591587949967844087802131978754232905197409544263060877250445098457509765625 : Int) * 138841634757451277466251995905609464974335301919877230578188581870498529370010010213184116163420641 * 3432653205060912405918489 := rfl
  have hBridge15 : (q11EdgeS001G002082P04LogP4 * (q11EdgeS001G002082P04LogY ^ 2)) = N3.frac (24790704319023474248867929402574936865457591587949967844087802131978754232905197409544263060877250445098457509765625) (476595182546061703240606656330565589217848471849606587141896135196514796491552808786911957942148898585814994940775666131449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (476595182546061703240606656330565589217848471849606587141896135196514796491552808786911957942148898585814994940775666131449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (476595182546061703240606656330565589217848471849606587141896135196514796491552808786911957942148898585814994940775666131449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24790704319023474248867929402574936865457591587949967844087802131978754232905197409544263060877250445098457509765625 : Int) * 476595182546061703240606656330565589217848471849606587141896135196514796491552808786911957942148898585814994940775666131449 = (24790704319023474248867929402574936865457591587949967844087802131978754232905197409544263060877250445098457509765625 : Int) * 476595182546061703240606656330565589217848471849606587141896135196514796491552808786911957942148898585814994940775666131449 := rfl
  have hBridge19 : (q11EdgeS001G002082P04LogP4 * (q11EdgeS001G002082P04LogY ^ 2)) = q11EdgeS001G002082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P04LogY ^ 2) 4 q11EdgeS001G002082P04LogP4 q11EdgeS001G002082P04LogP5 q11EdgeS001G002082P04LogP4_exact hBridge19
theorem q11EdgeS001G002082P04LogP6_exact : (q11EdgeS001G002082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P04LogP6 := by
  have hBridge1 : q11EdgeS001G002082P04LogP6 = N3.frac (2972669577926544816212005144218227301457313261365183582167171638138108947556626826085278986544262233119906032070581660570212368125244140625) (1635985980883329324974669399241780822135225792314810406162788318846758095479049407702043217165388408989214927539801865472220468421746705534253460561) := rfl
  have hBridge2 : q11EdgeS001G002082P04LogP5 = N3.frac (24790704319023474248867929402574936865457591587949967844087802131978754232905197409544263060877250445098457509765625) (476595182546061703240606656330565589217848471849606587141896135196514796491552808786911957942148898585814994940775666131449) := rfl
  have hBridge3 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hInt4 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge8 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge10 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge9.trans hBridge8
  have hInt11 : (476595182546061703240606656330565589217848471849606587141896135196514796491552808786911957942148898585814994940775666131449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1635985980883329324974669399241780822135225792314810406162788318846758095479049407702043217165388408989214927539801865472220468421746705534253460561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24790704319023474248867929402574936865457591587949967844087802131978754232905197409544263060877250445098457509765625 : Int) * (119910654399819837715225 : Int) * (1635985980883329324974669399241780822135225792314810406162788318846758095479049407702043217165388408989214927539801865472220468421746705534253460561 : Int) = (2972669577926544816212005144218227301457313261365183582167171638138108947556626826085278986544262233119906032070581660570212368125244140625 : Int) * 476595182546061703240606656330565589217848471849606587141896135196514796491552808786911957942148898585814994940775666131449 * 3432653205060912405918489 := rfl
  have hBridge15 : (q11EdgeS001G002082P04LogP5 * (q11EdgeS001G002082P04LogY ^ 2)) = N3.frac (2972669577926544816212005144218227301457313261365183582167171638138108947556626826085278986544262233119906032070581660570212368125244140625) (1635985980883329324974669399241780822135225792314810406162788318846758095479049407702043217165388408989214927539801865472220468421746705534253460561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1635985980883329324974669399241780822135225792314810406162788318846758095479049407702043217165388408989214927539801865472220468421746705534253460561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1635985980883329324974669399241780822135225792314810406162788318846758095479049407702043217165388408989214927539801865472220468421746705534253460561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2972669577926544816212005144218227301457313261365183582167171638138108947556626826085278986544262233119906032070581660570212368125244140625 : Int) * 1635985980883329324974669399241780822135225792314810406162788318846758095479049407702043217165388408989214927539801865472220468421746705534253460561 = (2972669577926544816212005144218227301457313261365183582167171638138108947556626826085278986544262233119906032070581660570212368125244140625 : Int) * 1635985980883329324974669399241780822135225792314810406162788318846758095479049407702043217165388408989214927539801865472220468421746705534253460561 := rfl
  have hBridge19 : (q11EdgeS001G002082P04LogP5 * (q11EdgeS001G002082P04LogY ^ 2)) = q11EdgeS001G002082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P04LogY ^ 2) 5 q11EdgeS001G002082P04LogP5 q11EdgeS001G002082P04LogP6 q11EdgeS001G002082P04LogP5_exact hBridge19
def q11EdgeS001G002082P04LogPositive : QI := ⟨((1108356316885 : Rat) / 1099511627776), ((277089079609 : Rat) / 274877906944)⟩
theorem q11EdgeS001G002082P04LogPositive_exact : logPos q11EdgeS001G002082P04LogArgument q11EdgeS001G002082P04LogK = q11EdgeS001G002082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082P04LogArgument q11EdgeS001G002082P04LogK q11EdgeS001G002082P04LogDown q11EdgeS001G002082P04LogUp q11EdgeS001G002082P04LogY q11EdgeS001G002082P04LogH0 q11EdgeS001G002082P04LogP6 q11EdgeS001G002082P04LogPositive
    q11EdgeS001G002082P04LogDown_exact q11EdgeS001G002082P04LogUp_exact q11EdgeS001G002082P04LogY_exact q11EdgeS001G002082P04LogH0_exact q11EdgeS001G002082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P04LogDown = N3.frac (753230449541) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082P04LogUp = N3.frac (376615224771) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G002082P04LogY = N3.frac (-346281178235) (1852742077317) := rfl
  have hBridge7 : q11EdgeS001G002082P04LogH0 = N3.frac (37134328864447279221375975364067049999536834241965727149615766711395197089946703069989718406140409833768152199068281859324348) (36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573) := rfl
  have hBridge8 : q11EdgeS001G002082P04LogP6 = N3.frac (2972669577926544816212005144218227301457313261365183582167171638138108947556626826085278986544262233119906032070581660570212368125244140625) (1635985980883329324974669399241780822135225792314810406162788318846758095479049407702043217165388408989214927539801865472220468421746705534253460561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753230449541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753230449540 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852742077317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852742077316 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346281178235 : Int) * 1 < (0 : Int) * 1852742077317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346281178234 rfl
  have hBridge16 : q11EdgeS001G002082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G002082P04LogY) = N3.frac (346281178235) (1852742077317) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346281178235) (1852742077317))
  have hInt18 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346281178235 : Int) * (37134328864447279221375975364067049999536834241965727149615766711395197089946703069989718406140409833768152199068281859324348 : Int) * (67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641 : Int) = (-12858919152146773450818106146991471155380271165589785079857475824354820049026787612429731359014167376083016233312170911463911746463165780 : Int) * 1852742077317 * 36697829056046751149526712537453550369774332332419707209926002410131639329849566276592220761545465191107754610439726292121573 := rfl
  have hBridge22 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogH0) = N3.frac (-12858919152146773450818106146991471155380271165589785079857475824354820049026787612429731359014167376083016233312170911463911746463165780) (67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12858919152146773450818106146991471155380271165589785079857475824354820049026787612429731359014167376083016233312170911463911746463165780 : Int) * (67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641 : Int) = (-25717838304293546901636212293982942310760542331179570159714951648709640098053575224859462718028334752166032466624341822927823492926331560 : Int) * 1 * 67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogH0)) = N3.frac (-25717838304293546901636212293982942310760542331179570159714951648709640098053575224859462718028334752166032466624341822927823492926331560) (67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1635985980883329324974669399241780822135225792314810406162788318846758095479049407702043217165388408989214927539801865472220468421746705534253460561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3031060064683269424168592351156529425141230329934179045939052928725084735608840625878362009556311473223831661099078140433593527820313791669133856818583072194837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346281178235 : Int) * (2972669577926544816212005144218227301457313261365183582167171638138108947556626826085278986544262233119906032070581660570212368125244140625 : Int) * (3031060064683269424168592351156529425141230329934179045939052928725084735608840625878362009556311473223831661099078140433593527820313791669133856818583072194837 : Int) = (1029379523947744087240424670891768847911682968703026275439926129591939428014704561719018840049233837063573300817884714104035980778579099062655029296875 : Int) * 1852742077317 * 1635985980883329324974669399241780822135225792314810406162788318846758095479049407702043217165388408989214927539801865472220468421746705534253460561 := rfl
  have hBridge32 : ((-q11EdgeS001G002082P04LogY) * q11EdgeS001G002082P04LogP6) = N3.frac (1029379523947744087240424670891768847911682968703026275439926129591939428014704561719018840049233837063573300817884714104035980778579099062655029296875) (3031060064683269424168592351156529425141230329934179045939052928725084735608840625878362009556311473223831661099078140433593527820313791669133856818583072194837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852742077317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346281178235 : Int) * (-346281178235 : Int) * (3432653205060912405918489 : Int) = (119910654399819837715225 : Int) * 1852742077317 * 1852742077317 := rfl
  have hBridge37 : (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) = N3.frac (119910654399819837715225) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G002082P04LogY ^ 2) = (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogY) := pow_two q11EdgeS001G002082P04LogY
  have hBridge39 : (q11EdgeS001G002082P04LogY ^ 2) = N3.frac (119910654399819837715225) (3432653205060912405918489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3432653205060912405918489 - (119910654399819837715225 : Int) * 1) * (3432653205060912405918489 : Int) = (3312742550661092568203264 : Int) * 1 * 3432653205060912405918489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G002082P04LogY ^ 2)) = N3.frac (3312742550661092568203264) (3432653205060912405918489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3031060064683269424168592351156529425141230329934179045939052928725084735608840625878362009556311473223831661099078140433593527820313791669133856818583072194837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3432653205060912405918489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2925178003732436626131570674541849325873001931678481988007389283025733564033657545796261551672706943085809292119880323219541068774856882822580353871280353574912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3312742550661092568203264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1029379523947744087240424670891768847911682968703026275439926129591939428014704561719018840049233837063573300817884714104035980778579099062655029296875 : Int) * 3432653205060912405918489 * (2925178003732436626131570674541849325873001931678481988007389283025733564033657545796261551672706943085809292119880323219541068774856882822580353871280353574912 : Int) = (1029379523947744087240424670891768847911682968703026275439926129591939428014704561719018840049233837063573300817884714104035980778579099062655029296875 : Int) * 3031060064683269424168592351156529425141230329934179045939052928725084735608840625878362009556311473223831661099078140433593527820313791669133856818583072194837 * (3312742550661092568203264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G002082P04LogY) * q11EdgeS001G002082P04LogP6) / ((1 : Rat) - (q11EdgeS001G002082P04LogY ^ 2))) = N3.frac (1029379523947744087240424670891768847911682968703026275439926129591939428014704561719018840049233837063573300817884714104035980778579099062655029296875) (2925178003732436626131570674541849325873001931678481988007389283025733564033657545796261551672706943085809292119880323219541068774856882822580353871280353574912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2925178003732436626131570674541849325873001931678481988007389283025733564033657545796261551672706943085809292119880323219541068774856882822580353871280353574912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1462589001866218313065785337270924662936500965839240994003694641512866782016828772898130775836353471542904646059940161609770534387428441411290176935640176787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1029379523947744087240424670891768847911682968703026275439926129591939428014704561719018840049233837063573300817884714104035980778579099062655029296875 : Int) * (1462589001866218313065785337270924662936500965839240994003694641512866782016828772898130775836353471542904646059940161609770534387428441411290176935640176787456 : Int) = (1029379523947744087240424670891768847911682968703026275439926129591939428014704561719018840049233837063573300817884714104035980778579099062655029296875 : Int) * 1 * 2925178003732436626131570674541849325873001931678481988007389283025733564033657545796261551672706943085809292119880323219541068774856882822580353871280353574912 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G002082P04LogY) * q11EdgeS001G002082P04LogP6) / ((1 : Rat) - (q11EdgeS001G002082P04LogY ^ 2)))) = N3.frac (1029379523947744087240424670891768847911682968703026275439926129591939428014704561719018840049233837063573300817884714104035980778579099062655029296875) (1462589001866218313065785337270924662936500965839240994003694641512866782016828772898130775836353471542904646059940161609770534387428441411290176935640176787456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G002082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G002082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G002082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G002082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((376615224771 : Int) * 1099511627776 - (753230449541 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G002082P04LogUp - q11EdgeS001G002082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753230449541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753230449541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753230449541 : Int) = (1 : Int) * 1099511627776 * (753230449541 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G002082P04LogUp - q11EdgeS001G002082P04LogDown) / q11EdgeS001G002082P04LogDown) = N3.frac (1) (753230449541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1462589001866218313065785337270924662936500965839240994003694641512866782016828772898130775836353471542904646059940161609770534387428441411290176935640176787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112619353143698810106065470969861199046110574369621556538284487396490742215295815513156069739399217308803657746615392443952331147831989988669343624044293612634112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25717838304293546901636212293982942310760542331179570159714951648709640098053575224859462718028334752166032466624341822927823492926331560 : Int) * 1462589001866218313065785337270924662936500965839240994003694641512866782016828772898130775836353471542904646059940161609770534387428441411290176935640176787456 - (1029379523947744087240424670891768847911682968703026275439926129591939428014704561719018840049233837063573300817884714104035980778579099062655029296875 : Int) * 67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641) * (112619353143698810106065470969861199046110574369621556538284487396490742215295815513156069739399217308803657746615392443952331147831989988669343624044293612634112 : Int) = (-42598288710089699486322615777125425894510355678057310343855350999024356493776256265991794276377149784296788436324298874654074643126654971003029367967449224965295 : Int) * 67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641 * 1462589001866218313065785337270924662936500965839240994003694641512866782016828772898130775836353471542904646059940161609770534387428441411290176935640176787456 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P04LogY) * q11EdgeS001G002082P04LogP6) / ((1 : Rat) - (q11EdgeS001G002082P04LogY ^ 2))))) = N3.frac (-42598288710089699486322615777125425894510355678057310343855350999024356493776256265991794276377149784296788436324298874654074643126654971003029367967449224965295) (112619353143698810106065470969861199046110574369621556538284487396490742215295815513156069739399217308803657746615392443952331147831989988669343624044293612634112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G002082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112619353143698810106065470969861199046110574369621556538284487396490742215295815513156069739399217308803657746615392443952331147831989988669343624044293612634112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53701092311715512326271758541994666598372733292399194974081271837468501193664462811067614431094750074769810555751510831810155462184901232084914981863161856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42598288710089699486322615777125425894510355678057310343855350999024356493776256265991794276377149784296788436324298874654074643126654971003029367967449224965295 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 112619353143698810106065470969861199046110574369621556538284487396490742215295815513156069739399217308803657746615392443952331147831989988669343624044293612634112) * (53701092311715512326271758541994666598372733292399194974081271837468501193664462811067614431094750074769810555751510831810155462184901232084914981863161856000000000000000000000 : Int) = (54133074524874490541080757234825133222249810156699958062732802560933864896154751458614621114024020752044273008589888148137811636453963645843604282770023002504804336971058449029 : Int) * 112619353143698810106065470969861199046110574369621556538284487396490742215295815513156069739399217308803657746615392443952331147831989988669343624044293612634112 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P04LogY) * q11EdgeS001G002082P04LogP6) / ((1 : Rat) - (q11EdgeS001G002082P04LogY ^ 2))))) + ((q11EdgeS001G002082P04LogK : Rat) * L2.lo)) = N3.frac (54133074524874490541080757234825133222249810156699958062732802560933864896154751458614621114024020752044273008589888148137811636453963645843604282770023002504804336971058449029) (53701092311715512326271758541994666598372733292399194974081271837468501193664462811067614431094750074769810555751510831810155462184901232084914981863161856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1462589001866218313065785337270924662936500965839240994003694641512866782016828772898130775836353471542904646059940161609770534387428441411290176935640176787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37539784381232936702021823656620399682036858123207185512761495798830247405098605171052023246466405769601219248871797481317443715943996662889781208014764537544704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25717838304293546901636212293982942310760542331179570159714951648709640098053575224859462718028334752166032466624341822927823492926331560 : Int) * 1462589001866218313065785337270924662936500965839240994003694641512866782016828772898130775836353471542904646059940161609770534387428441411290176935640176787456 + (1029379523947744087240424670891768847911682968703026275439926129591939428014704561719018840049233837063573300817884714104035980778579099062655029296875 : Int) * 67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641) * (37539784381232936702021823656620399682036858123207185512761495798830247405098605171052023246466405769601219248871797481317443715943996662889781208014764537544704 : Int) = (-14199429517188417599456675447366675525725984366552711054529768193758577512205861450575763923882749472238259176178003516233276223701704643700616037439524904415515 : Int) * 67991612038324218944643079068023599077492589974074006121227223907200842059412103188404940085468000889514095673333582585286225131129659641 * 1462589001866218313065785337270924662936500965839240994003694641512866782016828772898130775836353471542904646059940161609770534387428441411290176935640176787456 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P04LogY) * q11EdgeS001G002082P04LogP6) / ((1 : Rat) - (q11EdgeS001G002082P04LogY ^ 2))))) = N3.frac (-14199429517188417599456675447366675525725984366552711054529768193758577512205861450575763923882749472238259176178003516233276223701704643700616037439524904415515) (37539784381232936702021823656620399682036858123207185512761495798830247405098605171052023246466405769601219248871797481317443715943996662889781208014764537544704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37539784381232936702021823656620399682036858123207185512761495798830247405098605171052023246466405769601219248871797481317443715943996662889781208014764537544704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753230449541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37539784381232936702021823656620399682036858123207185512761495798830247405098605171052023246466405769601219248871797481317443715943996662889781208014764537544704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14199429517188417599456675447366675525725984366552711054529768193758577512205861450575763923882749472238259176178003516233276223701704643700616037439524904415515 : Int) * 753230449541 + (1 : Int) * 37539784381232936702021823656620399682036858123207185512761495798830247405098605171052023246466405769601219248871797481317443715943996662889781208014764537544704) * (37539784381232936702021823656620399682036858123207185512761495798830247405098605171052023246466405769601219248871797481317443715943996662889781208014764537544704 : Int) = (-14199429517138579220771760687855296639925040832917460461485120028352817556909213436828762533430563608716650726697476676724287152938642121206750190025132396556571 : Int) * 37539784381232936702021823656620399682036858123207185512761495798830247405098605171052023246466405769601219248871797481317443715943996662889781208014764537544704 * 753230449541 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P04LogY) * q11EdgeS001G002082P04LogP6) / ((1 : Rat) - (q11EdgeS001G002082P04LogY ^ 2))))) + ((q11EdgeS001G002082P04LogUp - q11EdgeS001G002082P04LogDown) / q11EdgeS001G002082P04LogDown)) = N3.frac (-14199429517138579220771760687855296639925040832917460461485120028352817556909213436828762533430563608716650726697476676724287152938642121206750190025132396556571) (37539784381232936702021823656620399682036858123207185512761495798830247405098605171052023246466405769601219248871797481317443715943996662889781208014764537544704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G002082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37539784381232936702021823656620399682036858123207185512761495798830247405098605171052023246466405769601219248871797481317443715943996662889781208014764537544704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17900364103905170775423919513998222199457577764133064991360423945822833731221487603689204810364916691589936851917170277270051820728300410694971660621053952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14199429517138579220771760687855296639925040832917460461485120028352817556909213436828762533430563608716650726697476676724287152938642121206750190025132396556571 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 37539784381232936702021823656620399682036858123207185512761495798830247405098605171052023246466405769601219248871797481317443715943996662889781208014764537544704) * (17900364103905170775423919513998222199457577764133064991360423945822833731221487603689204810364916691589936851917170277270051820728300410694971660621053952000000000000000000000 : Int) = (18044358200178710526059653698027123035153547603446369458622683591679370176128691714801002829716007511991548478479539297221871765266523704541347800732840743863086082480051955497 : Int) * 37539784381232936702021823656620399682036858123207185512761495798830247405098605171052023246466405769601219248871797481317443715943996662889781208014764537544704 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P04LogY) * q11EdgeS001G002082P04LogP6) / ((1 : Rat) - (q11EdgeS001G002082P04LogY ^ 2))))) + ((q11EdgeS001G002082P04LogUp - q11EdgeS001G002082P04LogDown) / q11EdgeS001G002082P04LogDown)) + ((q11EdgeS001G002082P04LogK : Rat) * L2.hi)) = N3.frac (18044358200178710526059653698027123035153547603446369458622683591679370176128691714801002829716007511991548478479539297221871765266523704541347800732840743863086082480051955497) (17900364103905170775423919513998222199457577764133064991360423945822833731221487603689204810364916691589936851917170277270051820728300410694971660621053952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53701092311715512326271758541994666598372733292399194974081271837468501193664462811067614431094750074769810555751510831810155462184901232084914981863161856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108356316885 : Int) * 53701092311715512326271758541994666598372733292399194974081271837468501193664462811067614431094750074769810555751510831810155462184901232084914981863161856000000000000000000000 ≤ (54133074524874490541080757234825133222249810156699958062732802560933864896154751458614621114024020752044273008589888148137811636453963645843604282770023002504804336971058449029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49873319055033664336024631626010539926157015374557776289750893442805881671117613402597747313156703531269249353488889965449884277493962801062331964239603243432892693513716629504 rfl
  have hInt115 : (54133074524874490541080757234825133222249810156699958062732802560933864896154751458614621114024020752044273008589888148137811636453963645843604282770023002504804336971058449029 : Int) * 1099511627776 < ((1108356316885 : Int)+1) * 53701092311715512326271758541994666598372733292399194974081271837468501193664462811067614431094750074769810555751510831810155462184901232084914981863161856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3827773256681847990247126915984126672215717917841418684330378394662619522546849408469867117938046543500561202262620866360271184690938431022583017623558612567107306486283370495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P04LogY) * q11EdgeS001G002082P04LogP6) / ((1 : Rat) - (q11EdgeS001G002082P04LogY ^ 2))))) + ((q11EdgeS001G002082P04LogK : Rat) * L2.lo))) = N3.frac (1108356316885) 1099511627776 := root129_rdn_cert (1108356316885 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17900364103905170775423919513998222199457577764133064991360423945822833731221487603689204810364916691589936851917170277270051820728300410694971660621053952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108356318436 : Int)-1) * 17900364103905170775423919513998222199457577764133064991360423945822833731221487603689204810364916691589936851917170277270051820728300410694971660621053952000000000000000000000 < (18044358200178710526059653698027123035153547603446369458622683591679370176128691714801002829716007511991548478479539297221871765266523704541347800732840743863086082480051955497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1344777599745495823836004054013650949178727690894148131778540737943329409178005649478170137568571242805738120936500953642393248569714348113788097249255906452920637558381084671 rfl
  have hInt119 : (18044358200178710526059653698027123035153547603446369458622683591679370176128691714801002829716007511991548478479539297221871765266523704541347800732840743863086082480051955497 : Int) * 1099511627776 ≤ (1108356318436 : Int) * 17900364103905170775423919513998222199457577764133064991360423945822833731221487603689204810364916691589936851917170277270051820728300410694971660621053952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16555586504159674951587915459984571250278850073238916859581883207879504322043481954211034672796345448784198730980669323627658572158586062581183563371798045547079362441618915328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P04LogY) * q11EdgeS001G002082P04LogP6) / ((1 : Rat) - (q11EdgeS001G002082P04LogY ^ 2))))) + ((q11EdgeS001G002082P04LogUp - q11EdgeS001G002082P04LogDown) / q11EdgeS001G002082P04LogDown)) + ((q11EdgeS001G002082P04LogK : Rat) * L2.hi))) = N3.frac (1108356318436) 1099511627776 := root129_rup_cert (1108356318436 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G002082P04LogPositive.lo = N3.frac (1108356316885) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G002082P04LogPositive.hi = N3.frac (277089079609) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108356316885 : Int) * 1099511627776 = (1108356316885 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P04LogY) * q11EdgeS001G002082P04LogP6) / ((1 : Rat) - (q11EdgeS001G002082P04LogY ^ 2))))) + ((q11EdgeS001G002082P04LogK : Rat) * L2.lo))) = q11EdgeS001G002082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108356318436 : Int) * 274877906944 = (277089079609 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G002082P04LogY * q11EdgeS001G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P04LogY) * q11EdgeS001G002082P04LogP6) / ((1 : Rat) - (q11EdgeS001G002082P04LogY ^ 2))))) + ((q11EdgeS001G002082P04LogUp - q11EdgeS001G002082P04LogDown) / q11EdgeS001G002082P04LogDown)) + ((q11EdgeS001G002082P04LogK : Rat) * L2.hi))) = q11EdgeS001G002082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G002082P04LogValue : QI := ⟨((1108356316885 : Rat) / 1099511627776), ((277089079609 : Rat) / 274877906944)⟩
theorem q11EdgeS001G002082P04LogValue_exact : logI q11EdgeS001G002082P04LogArgument = q11EdgeS001G002082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082P04LogArgument q11EdgeS001G002082P04LogK q11EdgeS001G002082P04LogPositive q11EdgeS001G002082P04LogValue q11EdgeS001G002082P04LogK_exact q11EdgeS001G002082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P04LogArgument = N3.frac (4290729728567258405246773379304394422602681) (1565824652692350529045644796730592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt7 : (0 : Int) * 1565824652692350529045644796730592025000000 < (4290729728567258405246773379304394422602681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4290729728567258405246773379304394422602680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P04LogPositive.lo = N3.frac (1108356316885) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G002082P04LogPositive.hi = N3.frac (277089079609) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G002082P04LogValue.lo = N3.frac (1108356316885) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G002082P04LogValue.hi = N3.frac (277089079609) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1108356316885 : Int) * 1099511627776 = (1108356316885 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G002082P04LogPositive.lo = q11EdgeS001G002082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (277089079609 : Int) * 274877906944 = (277089079609 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G002082P04LogPositive.hi = q11EdgeS001G002082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082P04AtanMagnitude : Rat := ((2069303495194397044459 : Rat) / 93342237725000000000)
def q11EdgeS001G002082P04AtanReduced : Rat := ((93342237725000000000 : Rat) / 2069303495194397044459)
def q11EdgeS001G002082P04AtanRatio : Rat := ((93342237725000000000 : Rat) / 2069303495194397044459)
def q11EdgeS001G002082P04AtanDown : Rat := ((6199602667 : Rat) / 137438953472)
def q11EdgeS001G002082P04AtanUp : Rat := ((49596821337 : Rat) / 1099511627776)
def q11EdgeS001G002082P04AtanIndex : Nat := 0
theorem q11EdgeS001G002082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082P04AtanArgument = q11EdgeS001G002082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082P04AtanArgument = N3.frac (2069303495194397044459) (93342237725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (0 : Int) * 93342237725000000000 ≤ (2069303495194397044459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069303495194397044459 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082P04AtanMagnitude = N3.frac (2069303495194397044459) (93342237725000000000) := rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2069303495194397044459 : Int) * 93342237725000000000 = (2069303495194397044459 : Int) * 93342237725000000000 := rfl
  have hBridge11 : q11EdgeS001G002082P04AtanArgument = q11EdgeS001G002082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082P04AtanMagnitude = q11EdgeS001G002082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G002082P04AtanMagnitude = N3.frac (2069303495194397044459) (93342237725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (1 : Int) * 93342237725000000000 < (2069303495194397044459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1975961257469397044458 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2069303495194397044459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2069303495194397044459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93342237725000000000 * (2069303495194397044459 : Int) = (93342237725000000000 : Int) * 1 * (2069303495194397044459 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082P04AtanMagnitude) = N3.frac (93342237725000000000) (2069303495194397044459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082P04AtanReduced = N3.frac (93342237725000000000) (2069303495194397044459) := rfl
  have hInt14 : (2069303495194397044459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2069303495194397044459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93342237725000000000 : Int) * 2069303495194397044459 = (93342237725000000000 : Int) * 2069303495194397044459 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082P04AtanMagnitude) = q11EdgeS001G002082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082P04AtanIndex_exact : atIdx q11EdgeS001G002082P04AtanReduced = q11EdgeS001G002082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G002082P04AtanReduced = N3.frac (93342237725000000000) (2069303495194397044459) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2069303495194397044459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2069303495194397044458 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (93342237725000000000 : Int) * 8 < (1 : Int) * 2069303495194397044459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1322565593394397044458 rfl
  have hBridge13 : q11EdgeS001G002082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082P04AtanIndex]
theorem q11EdgeS001G002082P04AtanRatio_exact : (q11EdgeS001G002082P04AtanReduced - (q11EdgeS001G002082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082P04AtanReduced * ((q11EdgeS001G002082P04AtanIndex : Rat) / 4)) = q11EdgeS001G002082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G002082P04AtanReduced = N3.frac (93342237725000000000) (2069303495194397044459) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2069303495194397044459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2069303495194397044459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93342237725000000000 : Int) * 1 - (0 : Int) * 2069303495194397044459) * (2069303495194397044459 : Int) = (93342237725000000000 : Int) * 2069303495194397044459 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082P04AtanReduced - ((q11EdgeS001G002082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (93342237725000000000) (2069303495194397044459) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2069303495194397044459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93342237725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2069303495194397044459 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082P04AtanReduced * ((q11EdgeS001G002082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082P04AtanReduced * ((q11EdgeS001G002082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2069303495194397044459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2069303495194397044459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (93342237725000000000 : Int) * 1 * (2069303495194397044459 : Int) = (93342237725000000000 : Int) * 2069303495194397044459 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P04AtanReduced - ((q11EdgeS001G002082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P04AtanReduced * ((q11EdgeS001G002082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (93342237725000000000) (2069303495194397044459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082P04AtanRatio = N3.frac (93342237725000000000) (2069303495194397044459) := rfl
  have hInt35 : (2069303495194397044459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2069303495194397044459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (93342237725000000000 : Int) * 2069303495194397044459 = (93342237725000000000 : Int) * 2069303495194397044459 := rfl
  have hBridge38 : ((q11EdgeS001G002082P04AtanReduced - ((q11EdgeS001G002082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P04AtanReduced * ((q11EdgeS001G002082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082P04AtanDown_exact : rdn q11EdgeS001G002082P04AtanRatio = q11EdgeS001G002082P04AtanDown := by
  have hBridge1 : q11EdgeS001G002082P04AtanRatio = N3.frac (93342237725000000000) (2069303495194397044459) := rfl
  have hInt2 : 0 < (2069303495194397044459 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49596821336 : Int) * 2069303495194397044459 ≤ (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152260247320528222776 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 < ((49596821336 : Int)+1) * 2069303495194397044459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917043247873868821682 rfl
  have hBridge5 : (rdn q11EdgeS001G002082P04AtanRatio) = N3.frac (49596821336) 1099511627776 := root129_rdn_cert (49596821336 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49596821336 : Int) * 137438953472 = (6199602667 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082P04AtanRatio) = q11EdgeS001G002082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082P04AtanUp_exact : rup q11EdgeS001G002082P04AtanRatio = q11EdgeS001G002082P04AtanUp := by
  have hBridge1 : q11EdgeS001G002082P04AtanRatio = N3.frac (93342237725000000000) (2069303495194397044459) := rfl
  have hInt2 : 0 < (2069303495194397044459 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49596821337 : Int)-1) * 2069303495194397044459 < (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152260247320528222775 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 ≤ (49596821337 : Int) * 2069303495194397044459 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1917043247873868821683 rfl
  have hBridge5 : (rup q11EdgeS001G002082P04AtanRatio) = N3.frac (49596821337) 1099511627776 := root129_rup_cert (49596821337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P04AtanUp = N3.frac (49596821337) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49596821337 : Int) * 1099511627776 = (49596821337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082P04AtanRatio) = q11EdgeS001G002082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082P04AtanH0 : Rat := ((8327359919266930082072988601505537369574546100056924304350622297677663198218832033648056841636651243701457424982077 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G002082P04AtanH1 : Rat := ((146869272091376316906318419342935651705430350457785939978803622355905134048115373583092006747 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G002082P04AtanH2 : Rat := ((4664033009716324296376812993046931210622759020116684973887588562769997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G002082P04AtanH3 : Rat := ((35268570075041142662014814492909334771446992015 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G002082P04AtanH4 : Rat := ((207438209587206327786623 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G002082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P04AtanP1 : Rat := ((38435073228673512889 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G002082P04AtanP2 : Rat := ((1477254854093495374401887290995649126321 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G002082P04AtanP3 : Rat := ((56778398494496900458185598276541870955952720563686782651369 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G002082P04AtanP4 : Rat := ((2182281903942794307332212079803015410793596313808131837435345902923770614995041 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G002082P04AtanP5 : Rat := ((83876164783650356114992040495119149169693203374921531549718376959908861059001497985540964784583449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G002082P04AtanP6 : Rat := ((3223786535599887892489673076379932980328086358565507824516046092093760566211459457824509165052803483211715433397574161 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G002082P04AtanH6_exact : hsum (-q11EdgeS001G002082P04AtanDown ^ 2) 6 0 = q11EdgeS001G002082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge8 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (-38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082P04AtanH5_exact : hsum (-q11EdgeS001G002082P04AtanDown ^ 2) 5 1 = q11EdgeS001G002082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge8 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (-38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-38435073228673512889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH6)) = q11EdgeS001G002082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P04AtanDown ^ 2) 5 0 q11EdgeS001G002082P04AtanH6 q11EdgeS001G002082P04AtanH5 q11EdgeS001G002082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ac634548d00eabd5 : q11EdgeS001G002082P04AtanH4 = N3.frac (207438209587206327786623) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanH4_exact : hsum (-q11EdgeS001G002082P04AtanDown ^ 2) 4 2 = q11EdgeS001G002082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge8 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (-38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P04AtanH4 = N3.frac (207438209587206327786623) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ac634548d00eabd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38435073228673512889 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-38435073228673512889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH5) = N3.frac (-38435073228673512889) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-38435073228673512889 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207438209587206327786623 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH5)) = N3.frac (207438209587206327786623) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207438209587206327786623 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207438209587206327786623 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH5)) = q11EdgeS001G002082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P04AtanDown ^ 2) 4 1 q11EdgeS001G002082P04AtanH5 q11EdgeS001G002082P04AtanH4 q11EdgeS001G002082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1cfba42d75c6d281 : q11EdgeS001G002082P04AtanH3 = N3.frac (35268570075041142662014814492909334771446992015) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanH3_exact : hsum (-q11EdgeS001G002082P04AtanDown ^ 2) 3 3 = q11EdgeS001G002082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge8 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (-38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P04AtanH3 = N3.frac (35268570075041142662014814492909334771446992015) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1cfba42d75c6d281
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P04AtanH4 = N3.frac (207438209587206327786623) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ac634548d00eabd5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-38435073228673512889 : Int) * (207438209587206327786623 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-7972902775909199168251892995095693432283847 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH4) = N3.frac (-7972902775909199168251892995095693432283847) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-7972902775909199168251892995095693432283847 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35268570075041142662014814492909334771446992015 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH4)) = N3.frac (35268570075041142662014814492909334771446992015) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35268570075041142662014814492909334771446992015 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35268570075041142662014814492909334771446992015 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH4)) = q11EdgeS001G002082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P04AtanDown ^ 2) 3 2 q11EdgeS001G002082P04AtanH4 q11EdgeS001G002082P04AtanH3 q11EdgeS001G002082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_39228ff447fa2d0c : q11EdgeS001G002082P04AtanH2 = N3.frac (4664033009716324296376812993046931210622759020116684973887588562769997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanH2_exact : hsum (-q11EdgeS001G002082P04AtanDown ^ 2) 2 4 = q11EdgeS001G002082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge8 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (-38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P04AtanH2 = N3.frac (4664033009716324296376812993046931210622759020116684973887588562769997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_39228ff447fa2d0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P04AtanH3 = N3.frac (35268570075041142662014814492909334771446992015) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1cfba42d75c6d281
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-38435073228673512889 : Int) * (35268570075041142662014814492909334771446992015 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1355550073504809609849474155843960716975250217693841692722382581335 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH3) = N3.frac (-1355550073504809609849474155843960716975250217693841692722382581335) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1355550073504809609849474155843960716975250217693841692722382581335 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4664033009716324296376812993046931210622759020116684973887588562769997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH3)) = N3.frac (4664033009716324296376812993046931210622759020116684973887588562769997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4664033009716324296376812993046931210622759020116684973887588562769997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4664033009716324296376812993046931210622759020116684973887588562769997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH3)) = q11EdgeS001G002082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P04AtanDown ^ 2) 2 3 q11EdgeS001G002082P04AtanH3 q11EdgeS001G002082P04AtanH2 q11EdgeS001G002082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1ffd2d60474c4bef : q11EdgeS001G002082P04AtanH1 = N3.frac (146869272091376316906318419342935651705430350457785939978803622355905134048115373583092006747) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanH1_exact : hsum (-q11EdgeS001G002082P04AtanDown ^ 2) 1 5 = q11EdgeS001G002082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge8 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (-38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P04AtanH1 = N3.frac (146869272091376316906318419342935651705430350457785939978803622355905134048115373583092006747) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1ffd2d60474c4bef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P04AtanH2 = N3.frac (4664033009716324296376812993046931210622759020116684973887588562769997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_39228ff447fa2d0c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-38435073228673512889 : Int) * (4664033009716324296376812993046931210622759020116684973887588562769997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-179262450269397446185003789116334295472524209973833113992766331864266028550494894521991333 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH2) = N3.frac (-179262450269397446185003789116334295472524209973833113992766331864266028550494894521991333) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-179262450269397446185003789116334295472524209973833113992766331864266028550494894521991333 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146869272091376316906318419342935651705430350457785939978803622355905134048115373583092006747 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH2)) = N3.frac (146869272091376316906318419342935651705430350457785939978803622355905134048115373583092006747) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146869272091376316906318419342935651705430350457785939978803622355905134048115373583092006747 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146869272091376316906318419342935651705430350457785939978803622355905134048115373583092006747 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH2)) = q11EdgeS001G002082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P04AtanDown ^ 2) 1 4 q11EdgeS001G002082P04AtanH2 q11EdgeS001G002082P04AtanH1 q11EdgeS001G002082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5d36b691eaa0833c : q11EdgeS001G002082P04AtanH0 = N3.frac (8327359919266930082072988601505537369574546100056924304350622297677663198218832033648056841636651243701457424982077) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanH0_exact : hsum (-q11EdgeS001G002082P04AtanDown ^ 2) 0 6 = q11EdgeS001G002082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge8 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (-38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P04AtanH0 = N3.frac (8327359919266930082072988601505537369574546100056924304350622297677663198218832033648056841636651243701457424982077) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5d36b691eaa0833c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P04AtanH1 = N3.frac (146869272091376316906318419342935651705430350457785939978803622355905134048115373583092006747) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1ffd2d60474c4bef
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-38435073228673512889 : Int) * (146869272091376316906318419342935651705430350457785939978803622355905134048115373583092006747 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-5644931227874023795350872798516697478755692677619928098159235874059576331817061112101396472249677648332979462083 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH1) = N3.frac (-5644931227874023795350872798516697478755692677619928098159235874059576331817061112101396472249677648332979462083) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-5644931227874023795350872798516697478755692677619928098159235874059576331817061112101396472249677648332979462083 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8327359919266930082072988601505537369574546100056924304350622297677663198218832033648056841636651243701457424982077 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH1)) = N3.frac (8327359919266930082072988601505537369574546100056924304350622297677663198218832033648056841636651243701457424982077) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8327359919266930082072988601505537369574546100056924304350622297677663198218832033648056841636651243701457424982077 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8327359919266930082072988601505537369574546100056924304350622297677663198218832033648056841636651243701457424982077 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P04AtanDown ^ 2)) * q11EdgeS001G002082P04AtanH1)) = q11EdgeS001G002082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P04AtanDown ^ 2) 0 5 q11EdgeS001G002082P04AtanH1 q11EdgeS001G002082P04AtanH0 q11EdgeS001G002082P04AtanH1_exact hBridge33
theorem q11EdgeS001G002082P04AtanP0_exact : (q11EdgeS001G002082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G002082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f862290d3631e130 : q11EdgeS001G002082P04AtanP1 = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanP1_exact : (q11EdgeS001G002082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G002082P04AtanP1 = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f862290d3631e130
  have hBridge2 : q11EdgeS001G002082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge10 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (38435073228673512889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P04AtanP0 * (q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38435073228673512889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (38435073228673512889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P04AtanP0 * (q11EdgeS001G002082P04AtanDown ^ 2)) = q11EdgeS001G002082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P04AtanDown ^ 2) 0 q11EdgeS001G002082P04AtanP0 q11EdgeS001G002082P04AtanP1 q11EdgeS001G002082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_819eec5a24dcb948 : q11EdgeS001G002082P04AtanP2 = N3.frac (1477254854093495374401887290995649126321) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanP2_exact : (q11EdgeS001G002082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G002082P04AtanP2 = N3.frac (1477254854093495374401887290995649126321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_819eec5a24dcb948
  have hBridge2 : q11EdgeS001G002082P04AtanP1 = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f862290d3631e130
  have hBridge3 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge10 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38435073228673512889 : Int) * (38435073228673512889 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1477254854093495374401887290995649126321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P04AtanP1 * (q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (1477254854093495374401887290995649126321) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1477254854093495374401887290995649126321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1477254854093495374401887290995649126321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P04AtanP1 * (q11EdgeS001G002082P04AtanDown ^ 2)) = q11EdgeS001G002082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P04AtanDown ^ 2) 1 q11EdgeS001G002082P04AtanP1 q11EdgeS001G002082P04AtanP2 q11EdgeS001G002082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a989aa7a698810ee : q11EdgeS001G002082P04AtanP3 = N3.frac (56778398494496900458185598276541870955952720563686782651369) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanP3_exact : (q11EdgeS001G002082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G002082P04AtanP3 = N3.frac (56778398494496900458185598276541870955952720563686782651369) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a989aa7a698810ee
  have hBridge2 : q11EdgeS001G002082P04AtanP2 = N3.frac (1477254854093495374401887290995649126321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_819eec5a24dcb948
  have hBridge3 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge10 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1477254854093495374401887290995649126321 : Int) * (38435073228673512889 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (56778398494496900458185598276541870955952720563686782651369 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P04AtanP2 * (q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (56778398494496900458185598276541870955952720563686782651369) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56778398494496900458185598276541870955952720563686782651369 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (56778398494496900458185598276541870955952720563686782651369 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P04AtanP2 * (q11EdgeS001G002082P04AtanDown ^ 2)) = q11EdgeS001G002082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P04AtanDown ^ 2) 2 q11EdgeS001G002082P04AtanP2 q11EdgeS001G002082P04AtanP3 q11EdgeS001G002082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6288f70ebd5aa955 : q11EdgeS001G002082P04AtanP4 = N3.frac (2182281903942794307332212079803015410793596313808131837435345902923770614995041) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanP4_exact : (q11EdgeS001G002082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G002082P04AtanP4 = N3.frac (2182281903942794307332212079803015410793596313808131837435345902923770614995041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6288f70ebd5aa955
  have hBridge2 : q11EdgeS001G002082P04AtanP3 = N3.frac (56778398494496900458185598276541870955952720563686782651369) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a989aa7a698810ee
  have hBridge3 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge10 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56778398494496900458185598276541870955952720563686782651369 : Int) * (38435073228673512889 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2182281903942794307332212079803015410793596313808131837435345902923770614995041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P04AtanP3 * (q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (2182281903942794307332212079803015410793596313808131837435345902923770614995041) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2182281903942794307332212079803015410793596313808131837435345902923770614995041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2182281903942794307332212079803015410793596313808131837435345902923770614995041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P04AtanP3 * (q11EdgeS001G002082P04AtanDown ^ 2)) = q11EdgeS001G002082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P04AtanDown ^ 2) 3 q11EdgeS001G002082P04AtanP3 q11EdgeS001G002082P04AtanP4 q11EdgeS001G002082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b8ef8ddba75d6f66 : q11EdgeS001G002082P04AtanP5 = N3.frac (83876164783650356114992040495119149169693203374921531549718376959908861059001497985540964784583449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanP5_exact : (q11EdgeS001G002082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G002082P04AtanP5 = N3.frac (83876164783650356114992040495119149169693203374921531549718376959908861059001497985540964784583449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b8ef8ddba75d6f66
  have hBridge2 : q11EdgeS001G002082P04AtanP4 = N3.frac (2182281903942794307332212079803015410793596313808131837435345902923770614995041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6288f70ebd5aa955
  have hBridge3 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge10 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2182281903942794307332212079803015410793596313808131837435345902923770614995041 : Int) * (38435073228673512889 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (83876164783650356114992040495119149169693203374921531549718376959908861059001497985540964784583449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P04AtanP4 * (q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (83876164783650356114992040495119149169693203374921531549718376959908861059001497985540964784583449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83876164783650356114992040495119149169693203374921531549718376959908861059001497985540964784583449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (83876164783650356114992040495119149169693203374921531549718376959908861059001497985540964784583449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P04AtanP4 * (q11EdgeS001G002082P04AtanDown ^ 2)) = q11EdgeS001G002082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P04AtanDown ^ 2) 4 q11EdgeS001G002082P04AtanP4 q11EdgeS001G002082P04AtanP5 q11EdgeS001G002082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2e1aeb5082c6f26a : q11EdgeS001G002082P04AtanP6 = N3.frac (3223786535599887892489673076379932980328086358565507824516046092093760566211459457824509165052803483211715433397574161) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanP6_exact : (q11EdgeS001G002082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G002082P04AtanP6 = N3.frac (3223786535599887892489673076379932980328086358565507824516046092093760566211459457824509165052803483211715433397574161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_2e1aeb5082c6f26a
  have hBridge2 : q11EdgeS001G002082P04AtanP5 = N3.frac (83876164783650356114992040495119149169693203374921531549718376959908861059001497985540964784583449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b8ef8ddba75d6f66
  have hBridge3 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6199602667 : Int) * (6199602667 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (38435073228673512889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P04AtanDown ^ 2) = (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanDown) := pow_two q11EdgeS001G002082P04AtanDown
  have hBridge10 : (q11EdgeS001G002082P04AtanDown ^ 2) = N3.frac (38435073228673512889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83876164783650356114992040495119149169693203374921531549718376959908861059001497985540964784583449 : Int) * (38435073228673512889 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3223786535599887892489673076379932980328086358565507824516046092093760566211459457824509165052803483211715433397574161 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P04AtanP5 * (q11EdgeS001G002082P04AtanDown ^ 2)) = N3.frac (3223786535599887892489673076379932980328086358565507824516046092093760566211459457824509165052803483211715433397574161) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3223786535599887892489673076379932980328086358565507824516046092093760566211459457824509165052803483211715433397574161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3223786535599887892489673076379932980328086358565507824516046092093760566211459457824509165052803483211715433397574161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P04AtanP5 * (q11EdgeS001G002082P04AtanDown ^ 2)) = q11EdgeS001G002082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P04AtanDown ^ 2) 5 q11EdgeS001G002082P04AtanP5 q11EdgeS001G002082P04AtanP6 q11EdgeS001G002082P04AtanP5_exact hBridge19
def q11EdgeS001G002082P04AtanSeries : QI := ⟨((12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973 : Rat) / (45045 * 2 ^ 481)), ((12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G002082P04AtanShifted : QI := ⟨((12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973 : Rat) / (45045 * 2 ^ 481)), ((12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G002082P04AtanPositive : QI := ⟨((8184253944390153950358874514350962298208630231000972190199778722382198714558805304086244174442266156517847375863274986468429834059509787364159799959454147663012889 : Rat) / (859165191650390625 * 2 ^ 481)), ((8184253944395032660307599483100509668759262401862125107517859025546111807053577227914129296219076349081496346198341541939556341478249884299380499887637424947944423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G002082P04AtanValue : QI := ⟨((1677545602643 : Rat) / 1099511627776), ((1677545602645 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4d64f5847e058e38 : q11EdgeS001G002082P04AtanSeries.lo = N3.frac (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b016eaa37fb8b158 : q11EdgeS001G002082P04AtanSeries.hi = N3.frac (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanSeries_exact : atser q11EdgeS001G002082P04AtanRatio = q11EdgeS001G002082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082P04AtanRatio q11EdgeS001G002082P04AtanDown q11EdgeS001G002082P04AtanUp q11EdgeS001G002082P04AtanH0 q11EdgeS001G002082P04AtanP6 q11EdgeS001G002082P04AtanSeries
    q11EdgeS001G002082P04AtanDown_exact q11EdgeS001G002082P04AtanUp_exact q11EdgeS001G002082P04AtanH0_exact q11EdgeS001G002082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P04AtanDown = N3.frac (6199602667) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G002082P04AtanUp = N3.frac (49596821337) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082P04AtanH0 = N3.frac (8327359919266930082072988601505537369574546100056924304350622297677663198218832033648056841636651243701457424982077) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5d36b691eaa0833c
  have hBridge7 : q11EdgeS001G002082P04AtanP6 = N3.frac (3223786535599887892489673076379932980328086358565507824516046092093760566211459457824509165052803483211715433397574161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_2e1aeb5082c6f26a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (6199602667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6199602667 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6199602667 : Int) * (8327359919266930082072988601505537369574546100056924304350622297677663198218832033648056841636651243701457424982077 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (51626322764556164421722229022554329691682520657227356769069237699792108670005220725429526934778179695400422403705836996399359 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanH0) = N3.frac (51626322764556164421722229022554329691682520657227356769069237699792108670005220725429526934778179695400422403705836996399359) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6199602667 : Int) * (3223786535599887892489673076379932980328086358565507824516046092093760566211459457824509165052803483211715433397574161 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (19986195603943755423179986474283127210123262723569040603079047336839405620343994140691201037627303670346240726536661639865887387 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanP6) = N3.frac (19986195603943755423179986474283127210123262723569040603079047336839405620343994140691201037627303670346240726536661639865887387) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19986195603943755423179986474283127210123262723569040603079047336839405620343994140691201037627303670346240726536661639865887387 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (19986195603943755423179986474283127210123262723569040603079047336839405620343994140691201037627303670346240726536661639865887387 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanP6) / (13 : Rat)) = N3.frac (19986195603943755423179986474283127210123262723569040603079047336839405620343994140691201037627303670346240726536661639865887387) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((51626322764556164421722229022554329691682520657227356769069237699792108670005220725429526934778179695400422403705836996399359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (19986195603943755423179986474283127210123262723569040603079047336839405620343994140691201037627303670346240726536661639865887387 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanH0) - ((q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanP6) / (13 : Rat))) = N3.frac (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((51626322764556164421722229022554329691682520657227356769069237699792108670005220725429526934778179695400422403705836996399359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (19986195603943755423179986474283127210123262723569040603079047336839405620343994140691201037627303670346240726536661639865887387 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12677517645371810103408408039650280832816538568634766717860547014911066737745967631958366388293892917033006273078875916703512561146480251821145680883 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanH0) + ((q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanP6) / (13 : Rat))) = N3.frac (12677517645371810103408408039650280832816538568634766717860547014911066737745967631958366388293892917033006273078875916703512561146480251821145680883) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49596821337 : Int) * 137438953472 - (6199602667 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G002082P04AtanUp - q11EdgeS001G002082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12677517645371810103408408039650280832816538568634766717860547014911066737745967631958366388293892917033006273078875916703512561146480251821145680883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanH0) + ((q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P04AtanUp - q11EdgeS001G002082P04AtanDown)) = N3.frac (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082P04AtanSeries.lo = N3.frac (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4d64f5847e058e38
  have hBridge52 : q11EdgeS001G002082P04AtanSeries.hi = N3.frac (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b016eaa37fb8b158
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanH0) - ((q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanP6) / (13 : Rat))) = q11EdgeS001G002082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanH0) + ((q11EdgeS001G002082P04AtanDown * q11EdgeS001G002082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P04AtanUp - q11EdgeS001G002082P04AtanDown)) = q11EdgeS001G002082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_209067eaf7c7f064 : q11EdgeS001G002082P04AtanShifted.lo = N3.frac (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26e6c8fa34170f7e : q11EdgeS001G002082P04AtanShifted.hi = N3.frac (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanShifted_exact : atanS q11EdgeS001G002082P04AtanReduced = q11EdgeS001G002082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082P04AtanReduced q11EdgeS001G002082P04AtanRatio q11EdgeS001G002082P04AtanIndex q11EdgeS001G002082P04AtanSeries q11EdgeS001G002082P04AtanShifted
    q11EdgeS001G002082P04AtanIndex_exact q11EdgeS001G002082P04AtanRatio_exact q11EdgeS001G002082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P04AtanSeries.lo = N3.frac (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4d64f5847e058e38
  have hBridge5 : q11EdgeS001G002082P04AtanSeries.hi = N3.frac (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b016eaa37fb8b158
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082P04AtanSeries.lo) = N3.frac (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082P04AtanSeries.hi) = N3.frac (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082P04AtanShifted.lo = N3.frac (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_209067eaf7c7f064
  have hBridge17 : q11EdgeS001G002082P04AtanShifted.hi = N3.frac (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_26e6c8fa34170f7e
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082P04AtanSeries.lo) = q11EdgeS001G002082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082P04AtanSeries.hi) = q11EdgeS001G002082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_79c38468f0703391 : q11EdgeS001G002082P04AtanPositive.lo = N3.frac (8184253944390153950358874514350962298208630231000972190199778722382198714558805304086244174442266156517847375863274986468429834059509787364159799959454147663012889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1f7d6d4288b8ef0 : q11EdgeS001G002082P04AtanPositive.hi = N3.frac (8184253944395032660307599483100509668759262401862125107517859025546111807053577227914129296219076349081496346198341541939556341478249884299380499887637424947944423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G002082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P04AtanPositive_exact : atanP q11EdgeS001G002082P04AtanMagnitude = q11EdgeS001G002082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082P04AtanMagnitude q11EdgeS001G002082P04AtanReduced q11EdgeS001G002082P04AtanShifted q11EdgeS001G002082P04AtanPositive
    q11EdgeS001G002082P04AtanReduced_exact q11EdgeS001G002082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P04AtanMagnitude = N3.frac (2069303495194397044459) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (1 : Int) * 93342237725000000000 < (2069303495194397044459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1975961257469397044458 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082P04AtanShifted.lo = N3.frac (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_209067eaf7c7f064
  have hBridge24 : q11EdgeS001G002082P04AtanShifted.hi = N3.frac (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_26e6c8fa34170f7e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (12677517645627594871657592511406486230678375789337577460768048905734345847293560575185460212170676322340830334099848946279717717279418268464590580723 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8184253944390153950358874514350962298208630231000972190199778722382198714558805304086244174442266156517847375863274986468429834059509787364159799959454147663012889 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P04AtanShifted.hi) = N3.frac (8184253944390153950358874514350962298208630231000972190199778722382198714558805304086244174442266156517847375863274986468429834059509787364159799959454147663012889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (12677517645371809964904072504320055750179232301852695151706336340577615358408169587661285439310013522042983082321661481204064326247415087550546088973 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8184253944395032660307599483100509668759262401862125107517859025546111807053577227914129296219076349081496346198341541939556341478249884299380499887637424947944423 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P04AtanShifted.lo) = N3.frac (8184253944395032660307599483100509668759262401862125107517859025546111807053577227914129296219076349081496346198341541939556341478249884299380499887637424947944423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082P04AtanPositive.lo = N3.frac (8184253944390153950358874514350962298208630231000972190199778722382198714558805304086244174442266156517847375863274986468429834059509787364159799959454147663012889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_79c38468f0703391
  have hBridge46 : q11EdgeS001G002082P04AtanPositive.hi = N3.frac (8184253944395032660307599483100509668759262401862125107517859025546111807053577227914129296219076349081496346198341541939556341478249884299380499887637424947944423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d1f7d6d4288b8ef0
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8184253944390153950358874514350962298208630231000972190199778722382198714558805304086244174442266156517847375863274986468429834059509787364159799959454147663012889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8184253944390153950358874514350962298208630231000972190199778722382198714558805304086244174442266156517847375863274986468429834059509787364159799959454147663012889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P04AtanShifted.hi) = q11EdgeS001G002082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8184253944395032660307599483100509668759262401862125107517859025546111807053577227914129296219076349081496346198341541939556341478249884299380499887637424947944423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8184253944395032660307599483100509668759262401862125107517859025546111807053577227914129296219076349081496346198341541939556341478249884299380499887637424947944423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P04AtanShifted.lo) = q11EdgeS001G002082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082P04AtanValue_exact : atanI q11EdgeS001G002082P04AtanArgument = q11EdgeS001G002082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082P04AtanArgument q11EdgeS001G002082P04AtanMagnitude q11EdgeS001G002082P04AtanPositive q11EdgeS001G002082P04AtanValue
    q11EdgeS001G002082P04AtanMagnitude_exact q11EdgeS001G002082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P04AtanArgument = N3.frac (2069303495194397044459) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (0 : Int) * 93342237725000000000 ≤ (2069303495194397044459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069303495194397044459 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P04AtanPositive.lo = N3.frac (8184253944390153950358874514350962298208630231000972190199778722382198714558805304086244174442266156517847375863274986468429834059509787364159799959454147663012889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_79c38468f0703391
  have hBridge10 : q11EdgeS001G002082P04AtanPositive.hi = N3.frac (8184253944395032660307599483100509668759262401862125107517859025546111807053577227914129296219076349081496346198341541939556341478249884299380499887637424947944423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d1f7d6d4288b8ef0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1677545602643 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8184253944390153950358874514350962298208630231000972190199778722382198714558805304086244174442266156517847375863274986468429834059509787364159799959454147663012889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3444504359792298572716244158503482878621873733556784398285687853657569015784188716059082063066897831604887434509188472950765536684006031894346297393967892858404864 rfl
  have hInt13 : (8184253944390153950358874514350962298208630231000972190199778722382198714558805304086244174442266156517847375863274986468429834059509787364159799959454147663012889 : Int) * 1099511627776 < ((1677545602643 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1919691023240838560408452466863993632091535817542749655152526457801967344961673953249358657014240620577668874708789482994266738114331553998210502606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G002082P04AtanPositive.lo) = N3.frac (1677545602643) 1099511627776 := root129_rdn_cert (1677545602643 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1677545602645 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8184253944395032660307599483100509668759262401862125107517859025546111807053577227914129296219076349081496346198341541939556341478249884299380499887637424947944423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3444507293928717325141108190482229977287263986910864832085120812922759392899377151103201537631449238797695664646915257406397290210209049848631003411404597911093247 rfl
  have hInt17 : (8184253944395032660307599483100509668759262401862125107517859025546111807053577227914129296219076349081496346198341541939556341478249884299380499887637424947944423 : Int) * 1099511627776 ≤ (1677545602645 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1919688089104419807983588434885246533426145564188669221353093498536776967846485518205239182449689213384860644571062698538634984588128536043925796588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G002082P04AtanPositive.hi) = N3.frac (1677545602645) 1099511627776 := root129_rup_cert (1677545602645 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082P04AtanValue.lo = N3.frac (1677545602643) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G002082P04AtanValue.hi = N3.frac (1677545602645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677545602643 : Int) * 1099511627776 = (1677545602643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082P04AtanPositive.lo) = q11EdgeS001G002082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677545602645 : Int) * 1099511627776 = (1677545602645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082P04AtanPositive.hi) = q11EdgeS001G002082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082P04 : EV := ⟨⟨((-194168454853 : Rat) / 274877906944), ((-776673818129 : Rat) / 1099511627776)⟩, ⟨((1108356316885 : Rat) / 2199023255552), ((277089079609 : Rat) / 549755813888)⟩, ⟨((1677545602643 : Rat) / 1099511627776), ((1677545602645 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G002082P04AtU_exact : edge q11EdgeS001G002082P04U q11EdgeS001G002082Y = q11EdgeS001G002082P04 := by
  refine q11Edge082_exact q11EdgeS001G002082P04U q11EdgeS001G002082Y q11EdgeS001G002082P04LogArgument q11EdgeS001G002082P04AtanArgument q11EdgeS001G002082P04LogValue q11EdgeS001G002082P04AtanValue q11EdgeS001G002082P04
    q11EdgeS001G002082P04LogArgument_exact q11EdgeS001G002082P04AtanArgument_exact q11EdgeS001G002082P04LogValue_exact q11EdgeS001G002082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P04U = N3.frac (2069303495194397044459) (1251329154416355205000) := rfl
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
  have hInt18 : (0 : Int) * 1251329154416355205000 ≤ (2069303495194397044459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069303495194397044459 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082P04LogValue.lo = N3.frac (1108356316885) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G002082P04LogValue.hi = N3.frac (277089079609) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1108356316885 : Int) * (2199023255552 : Int) = (1108356316885 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.lo) = N3.frac (1108356316885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (277089079609 : Int) * (549755813888 : Int) = (277089079609 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.hi) = N3.frac (277089079609) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082P04AtanValue.lo = N3.frac (1677545602643) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G002082P04AtanValue.hi = N3.frac (1677545602645) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1108356316885 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090666938667 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1090666938667) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2069303495194397044459 : Int) * (-1090666938667 : Int) * (2751701910911784741373120348160000 : Int) = (-2256920908276596170531010225196153 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2256920908276596170531010225196153) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (1677545602643 : Int) * (4299534235799663658395500544 : Int) = (489330813863847794709921875 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082P04AtanValue.lo) = N3.frac (489330813863847794709921875) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2256920908276596170531010225196153 : Int) * 4299534235799663658395500544 + (489330813863847794709921875 : Int) * 2751701910911784741373120348160000) * (2751701910911784741373120348160000 : Int) = (-1943749187403733581916660225196153 : Int) * 2751701910911784741373120348160000 * 4299534235799663658395500544 := rfl
  have hBridge57 : ((q11EdgeS001G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P04AtanValue.lo)) = N3.frac (-1943749187403733581916660225196153) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((277089079609 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272666734279 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.hi) - (1 : Rat)) = N3.frac (-272666734279) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687925477727946185343280087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2069303495194397044459 : Int) * (-272666734279 : Int) * (687925477727946185343280087040000 : Int) = (-564230226266776612371125102310061 : Int) * 1251329154416355205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.hi) - (1 : Rat))) = N3.frac (-564230226266776612371125102310061) (687925477727946185343280087040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (1677545602645 : Int) * (4299534235799663658395500544 : Int) = (489330813864431183695703125 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082P04AtanValue.hi) = N3.frac (489330813864431183695703125) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687925477727946185343280087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687925477727946185343280087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-564230226266776612371125102310061 : Int) * 4299534235799663658395500544 + (489330813864431183695703125 : Int) * 687925477727946185343280087040000) * (687925477727946185343280087040000 : Int) = (-485937296048467622979812602310061 : Int) * 687925477727946185343280087040000 * 4299534235799663658395500544 := rfl
  have hBridge77 : ((q11EdgeS001G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P04AtanValue.hi)) = N3.frac (-485937296048467622979812602310061) (687925477727946185343280087040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751701910911784741373120348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-776673819412 : Int) * 2751701910911784741373120348160000 ≤ (-1943749187403733581916660225196153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 598428530821876018825492558774272 rfl
  have hInt80 : (-1943749187403733581916660225196153 : Int) * 1099511627776 < ((-776673819412 : Int)+1) * 2751701910911784741373120348160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2153273380089908722547627789385727 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P04AtanValue.lo))) = N3.frac (-776673819412) 1099511627776 := root129_rdn_cert (-776673819412 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687925477727946185343280087040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-776673818129 : Int)-1) * 687925477727946185343280087040000 < (-485937296048467622979812602310061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549592440766771985981822063345663 rfl
  have hInt84 : (-485937296048467622979812602310061 : Int) * 1099511627776 ≤ (-776673818129 : Int) * 687925477727946185343280087040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138333036961174199361458023694336 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P04AtanValue.hi))) = N3.frac (-776673818129) 1099511627776 := root129_rup_cert (-776673818129 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082P04.g.lo = N3.frac (-194168454853) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-776673819412 : Int) * 274877906944 = (-194168454853 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P04AtanValue.lo))) = q11EdgeS001G002082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082P04.g.hi = N3.frac (-776673818129) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-776673818129 : Int) * 1099511627776 = (-776673818129 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P04AtanValue.hi))) = q11EdgeS001G002082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082P04.l.lo = N3.frac (1108356316885) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1108356316885 : Int) * 2199023255552 = (1108356316885 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.lo) = q11EdgeS001G002082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082P04.l.hi = N3.frac (277089079609) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (277089079609 : Int) * 549755813888 = (277089079609 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P04LogValue.hi) = q11EdgeS001G002082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082P04.a.lo = N3.frac (1677545602643) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1677545602643 : Int) * 1099511627776 = (1677545602643 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G002082P04AtanValue.lo = q11EdgeS001G002082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082P04.a.hi = N3.frac (1677545602645) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1677545602645 : Int) * 1099511627776 = (1677545602645 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G002082P04AtanValue.hi = q11EdgeS001G002082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082P04_exact : edge (q11EdgeS001G002082X - pinnedEdge 4) q11EdgeS001G002082Y = q11EdgeS001G002082P04 := by
  rw [q11EdgeS001G002082P04U_exact]
  exact q11EdgeS001G002082P04AtU_exact

end Li2Lean.P0.Q11Data
end
