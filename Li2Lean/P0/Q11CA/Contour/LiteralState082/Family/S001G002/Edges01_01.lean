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
def q11EdgeS001G002082P01U : Rat := ((1269275964050265123167 : Rat) / 625664577208177602500)
def q11EdgeS001G002082P01LogArgument : Rat := ((1613239666251607524623178148582993680109889 : Rat) / 391456163173087632261411199182648006250000)
def q11EdgeS001G002082P01AtanArgument : Rat := ((1269275964050265123167 : Rat) / 46671118862500000000)
theorem q11EdgeS001G002082P01U_exact : q11EdgeS001G002082X - pinnedEdge 1 = q11EdgeS001G002082P01U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 32 - (12 : Int) * 1251329154416355205000) * (625664577208177602500 : Int) = (1269275964050265123167 : Int) * 1251329154416355205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G002082X - pinnedEdge 1) = N3.frac (1269275964050265123167) (625664577208177602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082P01U = N3.frac (1269275964050265123167) (625664577208177602500) := rfl
  have hInt9 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269275964050265123167 : Int) * 625664577208177602500 = (1269275964050265123167 : Int) * 625664577208177602500 := rfl
  have hBridge12 : (q11EdgeS001G002082X - pinnedEdge 1) = q11EdgeS001G002082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082P01LogArgument_exact : q11EdgeS001G002082P01U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082P01LogArgument := by
  have hBridge1 : q11EdgeS001G002082P01U = N3.frac (1269275964050265123167) (625664577208177602500) := rfl
  have hInt2 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269275964050265123167 : Int) * (1269275964050265123167 : Int) * (391456163173087632261411199182648006250000 : Int) = (1611061472915729921329271898582993680109889 : Int) * 625664577208177602500 * 625664577208177602500 := rfl
  have hBridge6 : (q11EdgeS001G002082P01U * q11EdgeS001G002082P01U) = N3.frac (1611061472915729921329271898582993680109889) (391456163173087632261411199182648006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01U ^ 2) = (q11EdgeS001G002082P01U * q11EdgeS001G002082P01U) := pow_two q11EdgeS001G002082P01U
  have hBridge8 : (q11EdgeS001G002082P01U ^ 2) = N3.frac (1611061472915729921329271898582993680109889) (391456163173087632261411199182648006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt10 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62632986107694021161825791869223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18668447545000000 : Int) * (18668447545000000 : Int) * (62632986107694021161825791869223681 : Int) = (348510933740416527025000000000000 : Int) * 250265830883271041 * 250265830883271041 := rfl
  have hBridge14 : (q11EdgeS001G002082Y * q11EdgeS001G002082Y) = N3.frac (348510933740416527025000000000000) (62632986107694021161825791869223681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G002082Y ^ 2) = (q11EdgeS001G002082Y * q11EdgeS001G002082Y) := pow_two q11EdgeS001G002082Y
  have hBridge16 : (q11EdgeS001G002082Y ^ 2) = N3.frac (348510933740416527025000000000000) (62632986107694021161825791869223681) := hBridge15.trans hBridge14
  have hInt17 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62632986107694021161825791869223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1611061472915729921329271898582993680109889 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 391456163173087632261411199182648006250000) * (391456163173087632261411199182648006250000 : Int) = (1613239666251607524623178148582993680109889 : Int) * 391456163173087632261411199182648006250000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082P01U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (1613239666251607524623178148582993680109889) (391456163173087632261411199182648006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082P01LogArgument = N3.frac (1613239666251607524623178148582993680109889) (391456163173087632261411199182648006250000) := rfl
  have hInt23 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1613239666251607524623178148582993680109889 : Int) * 391456163173087632261411199182648006250000 = (1613239666251607524623178148582993680109889 : Int) * 391456163173087632261411199182648006250000 := rfl
  have hBridge26 : ((q11EdgeS001G002082P01U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082P01AtanArgument_exact : q11EdgeS001G002082P01U / q11EdgeS001G002082Y = q11EdgeS001G002082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G002082P01U = N3.frac (1269275964050265123167) (625664577208177602500) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46671118862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269275964050265123167 : Int) * 250265830883271041 * (46671118862500000000 : Int) = (1269275964050265123167 : Int) * 625664577208177602500 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082P01U / q11EdgeS001G002082Y) = N3.frac (1269275964050265123167) (46671118862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082P01AtanArgument = N3.frac (1269275964050265123167) (46671118862500000000) := rfl
  have hInt10 : (46671118862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (46671118862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1269275964050265123167 : Int) * 46671118862500000000 = (1269275964050265123167 : Int) * 46671118862500000000 := rfl
  have hBridge13 : (q11EdgeS001G002082P01U / q11EdgeS001G002082Y) = q11EdgeS001G002082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082P01LogK : Int := 2
def q11EdgeS001G002082P01LogDown : Rat := ((283201533515 : Rat) / 274877906944)
def q11EdgeS001G002082P01LogUp : Rat := ((1132806134061 : Rat) / 1099511627776)
def q11EdgeS001G002082P01LogY : Rat := ((8323626571 : Rat) / 558079440459)
theorem q11EdgeS001G002082P01LogK_exact : logRed q11EdgeS001G002082P01LogArgument = q11EdgeS001G002082P01LogK := by
  have hBridge1 : q11EdgeS001G002082P01LogArgument = N3.frac (1613239666251607524623178148582993680109889) (391456163173087632261411199182648006250000) := rfl
  have hInt2 : (391456163173087632261411199182648006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-110497338217855280270594728373858649900991 : Int) * 1613239666251607524623178148582993680109889 + (455373310726096196824714242629230652868456 : Int) * 391456163173087632261411199182648006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082P01LogArgument.num = (1613239666251607524623178148582993680109889 : Int) ∧ q11EdgeS001G002082P01LogArgument.den = (391456163173087632261411199182648006250000 : Nat) := N3.canonical hInt2 (-110497338217855280270594728373858649900991) (455373310726096196824714242629230652868456) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1613239666251607524623178148582993680109889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1613239666251607524623178148582993680109889 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1613239666251607524623178148582993680109889 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391456163173087632261411199182648006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391456163173087632261411199182648006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391456163173087632261411199182648006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1613239666251607524623178148582993680109889 : Int) * 1 * (1565824652692350529045644796730592025000000 : Int) = (1613239666251607524623178148582993680109889 : Int) * 391456163173087632261411199182648006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082P01LogArgument / pow2z (2 : Int)) = N3.frac (1613239666251607524623178148582993680109889) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1613239666251607524623178148582993680109889 : Int) * 3 ≤ (4 : Int) * 1565824652692350529045644796730592025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1423579612014579542313044741173387059670333 rfl
  have hBridge42 : (q11EdgeS001G002082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt45 : (2 : Int) * 1565824652692350529045644796730592025000000 ≤ (1613239666251607524623178148582993680109889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1708069693370121515778244852287796990329667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G002082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G002082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1613239666251607524623178148582993680109889 : Int) - (Nat.log2 391456163173087632261411199182648006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G002082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G002082P01LogDown_exact : rdn (q11EdgeS001G002082P01LogArgument / pow2z q11EdgeS001G002082P01LogK) = q11EdgeS001G002082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G002082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P01LogArgument = N3.frac (1613239666251607524623178148582993680109889) (391456163173087632261411199182648006250000) := rfl
  have hInt10 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1613239666251607524623178148582993680109889 : Int) * 1 * (1565824652692350529045644796730592025000000 : Int) = (1613239666251607524623178148582993680109889 : Int) * 391456163173087632261411199182648006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P01LogArgument / pow2z q11EdgeS001G002082P01LogK) = N3.frac (1613239666251607524623178148582993680109889) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1565824652692350529045644796730592025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132806134060 : Int) * 1565824652692350529045644796730592025000000 ≤ (1613239666251607524623178148582993680109889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 852188432527983702584889873427817444676864 rfl
  have hInt18 : (1613239666251607524623178148582993680109889 : Int) * 1099511627776 < ((1132806134060 : Int)+1) * 1565824652692350529045644796730592025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 713636220164366826460754923302774580323135 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082P01LogArgument / pow2z q11EdgeS001G002082P01LogK)) = N3.frac (1132806134060) 1099511627776 := root129_rdn_cert (1132806134060 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P01LogDown = N3.frac (283201533515) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132806134060 : Int) * 274877906944 = (283201533515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082P01LogArgument / pow2z q11EdgeS001G002082P01LogK)) = q11EdgeS001G002082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P01LogUp_exact : rup (q11EdgeS001G002082P01LogArgument / pow2z q11EdgeS001G002082P01LogK) = q11EdgeS001G002082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G002082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P01LogArgument = N3.frac (1613239666251607524623178148582993680109889) (391456163173087632261411199182648006250000) := rfl
  have hInt10 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1613239666251607524623178148582993680109889 : Int) * 1 * (1565824652692350529045644796730592025000000 : Int) = (1613239666251607524623178148582993680109889 : Int) * 391456163173087632261411199182648006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P01LogArgument / pow2z q11EdgeS001G002082P01LogK) = N3.frac (1613239666251607524623178148582993680109889) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1565824652692350529045644796730592025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132806134061 : Int)-1) * 1565824652692350529045644796730592025000000 < (1613239666251607524623178148582993680109889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 852188432527983702584889873427817444676863 rfl
  have hInt18 : (1613239666251607524623178148582993680109889 : Int) * 1099511627776 ≤ (1132806134061 : Int) * 1565824652692350529045644796730592025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 713636220164366826460754923302774580323136 rfl
  have hBridge19 : (rup (q11EdgeS001G002082P01LogArgument / pow2z q11EdgeS001G002082P01LogK)) = N3.frac (1132806134061) 1099511627776 := root129_rup_cert (1132806134061 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P01LogUp = N3.frac (1132806134061) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132806134061 : Int) * 1099511627776 = (1132806134061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082P01LogArgument / pow2z q11EdgeS001G002082P01LogK)) = q11EdgeS001G002082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P01LogY_exact : logCoordinate q11EdgeS001G002082P01LogDown = q11EdgeS001G002082P01LogY := by
  have hBridge1 : q11EdgeS001G002082P01LogDown = N3.frac (283201533515) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((283201533515 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (8323626571 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082P01LogDown - (1 : Rat)) = N3.frac (8323626571) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((283201533515 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (558079440459 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082P01LogDown + (1 : Rat)) = N3.frac (558079440459) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8323626571 : Int) * 274877906944 * (558079440459 : Int) = (8323626571 : Int) * 274877906944 * (558079440459 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082P01LogDown - (1 : Rat)) / (q11EdgeS001G002082P01LogDown + (1 : Rat))) = N3.frac (8323626571) (558079440459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082P01LogDown = ((q11EdgeS001G002082P01LogDown - (1 : Rat)) / (q11EdgeS001G002082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082P01LogDown = N3.frac (8323626571) (558079440459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt23 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8323626571 : Int) * 558079440459 = (8323626571 : Int) * 558079440459 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082P01LogDown = q11EdgeS001G002082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082P01LogH0 : Rat := ((376124753157958084151411485065274712598422111600297393864819892929127289168359388093029197485333757138336338855999939684 : Rat) / 376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795)
def q11EdgeS001G002082P01LogH1 : Rat := ((402572754037379026816233382770921038675696151541884077445736360326922010838506934059422386268729 : Rat) / 1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195)
def q11EdgeS001G002082P01LogH2 : Rat := ((775558611108833244525315217184185811106974780416441926046400360618377504 : Rat) / 3877176892202891801275808198759348064102701628213965778714960568378442595)
def q11EdgeS001G002082P01LogH3 : Rat := ((355738338113568355113846968132977357053362147117 : Rat) / 2489737521593558891015462419720506215739564443199)
def q11EdgeS001G002082P01LogH4 : Rat := ((126911215752850996385180 : Rat) / 1141993093497778595812497)
def q11EdgeS001G002082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P01LogP1 : Rat := ((69282759293457218041 : Rat) / 311452661863030526130681)
def q11EdgeS001G002082P01LogP2 : Rat := ((4800100735315132514807249058363015877681 : Rat) / 97002760581567229520082951417682060353489523761)
def q11EdgeS001G002082P01LogP3 : Rat := ((332564223829185323178591839208141311573973686825978202442921 : Rat) / 30211767991191364685266037912410504395605467232836096976999692740611241)
def q11EdgeS001G002082P01LogP4 : Rat := ((23040967069172875856996657678641481869570267269609035854793841476444506753937761 : Rat) / 9409535560444853116223485884586988396282350112711524579693029409547062492781698728778583585121)
def q11EdgeS001G002082P01LogP5 : Rat := ((1596341775341978784430983257644510143581636514471741100458345281360732091563907180289609665120346201 : Rat) / 2930624897195392272178020844912144428608145697220819548616460712108350251563888902347687468087372957558456485133197401)
def q11EdgeS001G002082P01LogP6 : Rat := ((110598962971108475139332870655578693905427412729418174284391305717408709833727964839830062724737132864450986612263012241 : Rat) / 912750925153575107026893167485879246450319875718745928049477278240161186231544399063003090355472804245773178884417631559045245980554295560081)
theorem q11EdgeS001G002082P01LogH6_exact : hsum (q11EdgeS001G002082P01LogY ^ 2) 6 0 = q11EdgeS001G002082P01LogH6 := by
  have hBridge1 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt2 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge6 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge8 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082P01LogH5_exact : hsum (q11EdgeS001G002082P01LogY ^ 2) 5 1 = q11EdgeS001G002082P01LogH5 := by
  have hBridge1 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt2 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge6 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge8 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69282759293457218041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 311452661863030526130681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH6)) = q11EdgeS001G002082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P01LogY ^ 2) 5 0 q11EdgeS001G002082P01LogH6 q11EdgeS001G002082P01LogH5 q11EdgeS001G002082P01LogH6_exact hBridge32
theorem q11EdgeS001G002082P01LogH4_exact : hsum (q11EdgeS001G002082P01LogY ^ 2) 4 2 = q11EdgeS001G002082P01LogH4 := by
  have hBridge1 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt2 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge6 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge8 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P01LogH4 = N3.frac (126911215752850996385180) (1141993093497778595812497) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3425979280493335787437491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69282759293457218041 : Int) * (1 : Int) * (3425979280493335787437491 : Int) = (69282759293457218041 : Int) * 311452661863030526130681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH5) = N3.frac (69282759293457218041) (3425979280493335787437491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3425979280493335787437491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1141993093497778595812497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3425979280493335787437491 + (69282759293457218041 : Int) * 9) * (1141993093497778595812497 : Int) = (126911215752850996385180 : Int) * 9 * 3425979280493335787437491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH5)) = N3.frac (126911215752850996385180) (1141993093497778595812497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1141993093497778595812497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1141993093497778595812497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126911215752850996385180 : Int) * 1141993093497778595812497 = (126911215752850996385180 : Int) * 1141993093497778595812497 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH5)) = q11EdgeS001G002082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P01LogY ^ 2) 4 1 q11EdgeS001G002082P01LogH5 q11EdgeS001G002082P01LogH4 q11EdgeS001G002082P01LogH5_exact hBridge32
theorem q11EdgeS001G002082P01LogH3_exact : hsum (q11EdgeS001G002082P01LogY ^ 2) 3 3 = q11EdgeS001G002082P01LogH3 := by
  have hBridge1 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt2 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge6 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge8 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P01LogH3 = N3.frac (355738338113568355113846968132977357053362147117) (2489737521593558891015462419720506215739564443199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P01LogH4 = N3.frac (126911215752850996385180) (1141993093497778595812497) := rfl
  have hInt19 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1141993093497778595812497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355676788799079841573637488531500887962794920457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69282759293457218041 : Int) * (126911215752850996385180 : Int) * (355676788799079841573637488531500887962794920457 : Int) = (8792759212644791458497085925209870081032380 : Int) * 311452661863030526130681 * 1141993093497778595812497 := rfl
  have hBridge23 : ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH4) = N3.frac (8792759212644791458497085925209870081032380) (355676788799079841573637488531500887962794920457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355676788799079841573637488531500887962794920457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2489737521593558891015462419720506215739564443199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 355676788799079841573637488531500887962794920457 + (8792759212644791458497085925209870081032380 : Int) * 7) * (2489737521593558891015462419720506215739564443199 : Int) = (355738338113568355113846968132977357053362147117 : Int) * 7 * 355676788799079841573637488531500887962794920457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH4)) = N3.frac (355738338113568355113846968132977357053362147117) (2489737521593558891015462419720506215739564443199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2489737521593558891015462419720506215739564443199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2489737521593558891015462419720506215739564443199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (355738338113568355113846968132977357053362147117 : Int) * 2489737521593558891015462419720506215739564443199 = (355738338113568355113846968132977357053362147117 : Int) * 2489737521593558891015462419720506215739564443199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH4)) = q11EdgeS001G002082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P01LogY ^ 2) 3 2 q11EdgeS001G002082P01LogH4 q11EdgeS001G002082P01LogH3 q11EdgeS001G002082P01LogH4_exact hBridge32
theorem q11EdgeS001G002082P01LogH2_exact : hsum (q11EdgeS001G002082P01LogY ^ 2) 2 4 = q11EdgeS001G002082P01LogH2 := by
  have hBridge1 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt2 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge6 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge8 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P01LogH2 = N3.frac (775558611108833244525315217184185811106974780416441926046400360618377504) (3877176892202891801275808198759348064102701628213965778714960568378442595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P01LogH3 = N3.frac (355738338113568355113846968132977357053362147117) (2489737521593558891015462419720506215739564443199) := rfl
  have hInt19 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2489737521593558891015462419720506215739564443199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (775435378440578360255161639751869612820540325642793155742992113675688519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69282759293457218041 : Int) * (355738338113568355113846968132977357053362147117 : Int) * (775435378440578360255161639751869612820540325642793155742992113675688519 : Int) = (24646533650976854030715486463239657286890954729754060681649388537797 : Int) * 311452661863030526130681 * 2489737521593558891015462419720506215739564443199 := rfl
  have hBridge23 : ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH3) = N3.frac (24646533650976854030715486463239657286890954729754060681649388537797) (775435378440578360255161639751869612820540325642793155742992113675688519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (775435378440578360255161639751869612820540325642793155742992113675688519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3877176892202891801275808198759348064102701628213965778714960568378442595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 775435378440578360255161639751869612820540325642793155742992113675688519 + (24646533650976854030715486463239657286890954729754060681649388537797 : Int) * 5) * (3877176892202891801275808198759348064102701628213965778714960568378442595 : Int) = (775558611108833244525315217184185811106974780416441926046400360618377504 : Int) * 5 * 775435378440578360255161639751869612820540325642793155742992113675688519 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH3)) = N3.frac (775558611108833244525315217184185811106974780416441926046400360618377504) (3877176892202891801275808198759348064102701628213965778714960568378442595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3877176892202891801275808198759348064102701628213965778714960568378442595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3877176892202891801275808198759348064102701628213965778714960568378442595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (775558611108833244525315217184185811106974780416441926046400360618377504 : Int) * 3877176892202891801275808198759348064102701628213965778714960568378442595 = (775558611108833244525315217184185811106974780416441926046400360618377504 : Int) * 3877176892202891801275808198759348064102701628213965778714960568378442595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH3)) = q11EdgeS001G002082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P01LogY ^ 2) 2 3 q11EdgeS001G002082P01LogH3 q11EdgeS001G002082P01LogH2 q11EdgeS001G002082P01LogH3_exact hBridge32
theorem q11EdgeS001G002082P01LogH1_exact : hsum (q11EdgeS001G002082P01LogY ^ 2) 1 5 = q11EdgeS001G002082P01LogH1 := by
  have hBridge1 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt2 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge6 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge8 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P01LogH1 = N3.frac (402572754037379026816233382770921038675696151541884077445736360326922010838506934059422386268729) (1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P01LogH2 = N3.frac (775558611108833244525315217184185811106974780416441926046400360618377504) (3877176892202891801275808198759348064102701628213965778714960568378442595) := rfl
  have hInt19 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3877176892202891801275808198759348064102701628213965778714960568378442595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69282759293457218041 : Int) * (775558611108833244525315217184185811106974780416441926046400360618377504 : Int) * (1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 : Int) = (53732840571421288895375485810979501395618942557748203312324474075448647289821772782977349664 : Int) * 311452661863030526130681 * 3877176892202891801275808198759348064102701628213965778714960568378442595 := rfl
  have hBridge23 : ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH2) = N3.frac (53732840571421288895375485810979501395618942557748203312324474075448647289821772782977349664) (1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 + (53732840571421288895375485810979501395618942557748203312324474075448647289821772782977349664 : Int) * 3) * (1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 : Int) = (402572754037379026816233382770921038675696151541884077445736360326922010838506934059422386268729 : Int) * 3 * 1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH2)) = N3.frac (402572754037379026816233382770921038675696151541884077445736360326922010838506934059422386268729) (1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402572754037379026816233382770921038675696151541884077445736360326922010838506934059422386268729 : Int) * 1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 = (402572754037379026816233382770921038675696151541884077445736360326922010838506934059422386268729 : Int) * 1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH2)) = q11EdgeS001G002082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P01LogY ^ 2) 1 4 q11EdgeS001G002082P01LogH2 q11EdgeS001G002082P01LogH1 q11EdgeS001G002082P01LogH2_exact hBridge32
theorem q11EdgeS001G002082P01LogH0_exact : hsum (q11EdgeS001G002082P01LogY ^ 2) 0 6 = q11EdgeS001G002082P01LogH0 := by
  have hBridge1 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt2 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge6 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge8 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P01LogH0 = N3.frac (376124753157958084151411485065274712598422111600297393864819892929127289168359388093029197485333757138336338855999939684) (376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P01LogH1 = N3.frac (402572754037379026816233382770921038675696151541884077445736360326922010838506934059422386268729) (1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195) := rfl
  have hInt19 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (69282759293457218041 : Int) * (402572754037379026816233382770921038675696151541884077445736360326922010838506934059422386268729 : Int) * (376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 : Int) = (27891351216075888565476634882844260376747123625551792374101541889006884326978958409305747454227585001089930572939889 : Int) * 311452661863030526130681 * 1207557063590422816582014021855330177522901597797978987727272107558539686573651336859918226757195 := rfl
  have hBridge23 : ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH1) = N3.frac (27891351216075888565476634882844260376747123625551792374101541889006884326978958409305747454227585001089930572939889) (376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 + (27891351216075888565476634882844260376747123625551792374101541889006884326978958409305747454227585001089930572939889 : Int) * 1) * (376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 : Int) = (376124753157958084151411485065274712598422111600297393864819892929127289168359388093029197485333757138336338855999939684 : Int) * 1 * 376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH1)) = N3.frac (376124753157958084151411485065274712598422111600297393864819892929127289168359388093029197485333757138336338855999939684) (376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (376124753157958084151411485065274712598422111600297393864819892929127289168359388093029197485333757138336338855999939684 : Int) * 376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 = (376124753157958084151411485065274712598422111600297393864819892929127289168359388093029197485333757138336338855999939684 : Int) * 376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P01LogY ^ 2) * q11EdgeS001G002082P01LogH1)) = q11EdgeS001G002082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P01LogY ^ 2) 0 5 q11EdgeS001G002082P01LogH1 q11EdgeS001G002082P01LogH0 q11EdgeS001G002082P01LogH1_exact hBridge32
theorem q11EdgeS001G002082P01LogP0_exact : (q11EdgeS001G002082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P01LogP0 := by
  have hBridge1 : q11EdgeS001G002082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082P01LogP1_exact : (q11EdgeS001G002082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P01LogP1 := by
  have hBridge1 : q11EdgeS001G002082P01LogP1 = N3.frac (69282759293457218041) (311452661863030526130681) := rfl
  have hBridge2 : q11EdgeS001G002082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt4 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge8 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge10 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (69282759293457218041 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 1 * 311452661863030526130681 := rfl
  have hBridge15 : (q11EdgeS001G002082P01LogP0 * (q11EdgeS001G002082P01LogY ^ 2)) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69282759293457218041 : Int) * 311452661863030526130681 = (69282759293457218041 : Int) * 311452661863030526130681 := rfl
  have hBridge19 : (q11EdgeS001G002082P01LogP0 * (q11EdgeS001G002082P01LogY ^ 2)) = q11EdgeS001G002082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P01LogY ^ 2) 0 q11EdgeS001G002082P01LogP0 q11EdgeS001G002082P01LogP1 q11EdgeS001G002082P01LogP0_exact hBridge19
theorem q11EdgeS001G002082P01LogP2_exact : (q11EdgeS001G002082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P01LogP2 := by
  have hBridge1 : q11EdgeS001G002082P01LogP2 = N3.frac (4800100735315132514807249058363015877681) (97002760581567229520082951417682060353489523761) := rfl
  have hBridge2 : q11EdgeS001G002082P01LogP1 = N3.frac (69282759293457218041) (311452661863030526130681) := rfl
  have hBridge3 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt4 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge8 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge10 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge9.trans hBridge8
  have hInt11 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97002760581567229520082951417682060353489523761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69282759293457218041 : Int) * (69282759293457218041 : Int) * (97002760581567229520082951417682060353489523761 : Int) = (4800100735315132514807249058363015877681 : Int) * 311452661863030526130681 * 311452661863030526130681 := rfl
  have hBridge15 : (q11EdgeS001G002082P01LogP1 * (q11EdgeS001G002082P01LogY ^ 2)) = N3.frac (4800100735315132514807249058363015877681) (97002760581567229520082951417682060353489523761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97002760581567229520082951417682060353489523761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97002760581567229520082951417682060353489523761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4800100735315132514807249058363015877681 : Int) * 97002760581567229520082951417682060353489523761 = (4800100735315132514807249058363015877681 : Int) * 97002760581567229520082951417682060353489523761 := rfl
  have hBridge19 : (q11EdgeS001G002082P01LogP1 * (q11EdgeS001G002082P01LogY ^ 2)) = q11EdgeS001G002082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P01LogY ^ 2) 1 q11EdgeS001G002082P01LogP1 q11EdgeS001G002082P01LogP2 q11EdgeS001G002082P01LogP1_exact hBridge19
theorem q11EdgeS001G002082P01LogP3_exact : (q11EdgeS001G002082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P01LogP3 := by
  have hBridge1 : q11EdgeS001G002082P01LogP3 = N3.frac (332564223829185323178591839208141311573973686825978202442921) (30211767991191364685266037912410504395605467232836096976999692740611241) := rfl
  have hBridge2 : q11EdgeS001G002082P01LogP2 = N3.frac (4800100735315132514807249058363015877681) (97002760581567229520082951417682060353489523761) := rfl
  have hBridge3 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt4 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge8 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge10 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge9.trans hBridge8
  have hInt11 : (97002760581567229520082951417682060353489523761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30211767991191364685266037912410504395605467232836096976999692740611241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4800100735315132514807249058363015877681 : Int) * (69282759293457218041 : Int) * (30211767991191364685266037912410504395605467232836096976999692740611241 : Int) = (332564223829185323178591839208141311573973686825978202442921 : Int) * 97002760581567229520082951417682060353489523761 * 311452661863030526130681 := rfl
  have hBridge15 : (q11EdgeS001G002082P01LogP2 * (q11EdgeS001G002082P01LogY ^ 2)) = N3.frac (332564223829185323178591839208141311573973686825978202442921) (30211767991191364685266037912410504395605467232836096976999692740611241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30211767991191364685266037912410504395605467232836096976999692740611241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30211767991191364685266037912410504395605467232836096976999692740611241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (332564223829185323178591839208141311573973686825978202442921 : Int) * 30211767991191364685266037912410504395605467232836096976999692740611241 = (332564223829185323178591839208141311573973686825978202442921 : Int) * 30211767991191364685266037912410504395605467232836096976999692740611241 := rfl
  have hBridge19 : (q11EdgeS001G002082P01LogP2 * (q11EdgeS001G002082P01LogY ^ 2)) = q11EdgeS001G002082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P01LogY ^ 2) 2 q11EdgeS001G002082P01LogP2 q11EdgeS001G002082P01LogP3 q11EdgeS001G002082P01LogP2_exact hBridge19
theorem q11EdgeS001G002082P01LogP4_exact : (q11EdgeS001G002082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P01LogP4 := by
  have hBridge1 : q11EdgeS001G002082P01LogP4 = N3.frac (23040967069172875856996657678641481869570267269609035854793841476444506753937761) (9409535560444853116223485884586988396282350112711524579693029409547062492781698728778583585121) := rfl
  have hBridge2 : q11EdgeS001G002082P01LogP3 = N3.frac (332564223829185323178591839208141311573973686825978202442921) (30211767991191364685266037912410504395605467232836096976999692740611241) := rfl
  have hBridge3 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt4 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge8 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge10 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge9.trans hBridge8
  have hInt11 : (30211767991191364685266037912410504395605467232836096976999692740611241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9409535560444853116223485884586988396282350112711524579693029409547062492781698728778583585121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (332564223829185323178591839208141311573973686825978202442921 : Int) * (69282759293457218041 : Int) * (9409535560444853116223485884586988396282350112711524579693029409547062492781698728778583585121 : Int) = (23040967069172875856996657678641481869570267269609035854793841476444506753937761 : Int) * 30211767991191364685266037912410504395605467232836096976999692740611241 * 311452661863030526130681 := rfl
  have hBridge15 : (q11EdgeS001G002082P01LogP3 * (q11EdgeS001G002082P01LogY ^ 2)) = N3.frac (23040967069172875856996657678641481869570267269609035854793841476444506753937761) (9409535560444853116223485884586988396282350112711524579693029409547062492781698728778583585121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9409535560444853116223485884586988396282350112711524579693029409547062492781698728778583585121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9409535560444853116223485884586988396282350112711524579693029409547062492781698728778583585121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23040967069172875856996657678641481869570267269609035854793841476444506753937761 : Int) * 9409535560444853116223485884586988396282350112711524579693029409547062492781698728778583585121 = (23040967069172875856996657678641481869570267269609035854793841476444506753937761 : Int) * 9409535560444853116223485884586988396282350112711524579693029409547062492781698728778583585121 := rfl
  have hBridge19 : (q11EdgeS001G002082P01LogP3 * (q11EdgeS001G002082P01LogY ^ 2)) = q11EdgeS001G002082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P01LogY ^ 2) 3 q11EdgeS001G002082P01LogP3 q11EdgeS001G002082P01LogP4 q11EdgeS001G002082P01LogP3_exact hBridge19
theorem q11EdgeS001G002082P01LogP5_exact : (q11EdgeS001G002082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P01LogP5 := by
  have hBridge1 : q11EdgeS001G002082P01LogP5 = N3.frac (1596341775341978784430983257644510143581636514471741100458345281360732091563907180289609665120346201) (2930624897195392272178020844912144428608145697220819548616460712108350251563888902347687468087372957558456485133197401) := rfl
  have hBridge2 : q11EdgeS001G002082P01LogP4 = N3.frac (23040967069172875856996657678641481869570267269609035854793841476444506753937761) (9409535560444853116223485884586988396282350112711524579693029409547062492781698728778583585121) := rfl
  have hBridge3 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt4 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge8 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge10 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge9.trans hBridge8
  have hInt11 : (9409535560444853116223485884586988396282350112711524579693029409547062492781698728778583585121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2930624897195392272178020844912144428608145697220819548616460712108350251563888902347687468087372957558456485133197401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23040967069172875856996657678641481869570267269609035854793841476444506753937761 : Int) * (69282759293457218041 : Int) * (2930624897195392272178020844912144428608145697220819548616460712108350251563888902347687468087372957558456485133197401 : Int) = (1596341775341978784430983257644510143581636514471741100458345281360732091563907180289609665120346201 : Int) * 9409535560444853116223485884586988396282350112711524579693029409547062492781698728778583585121 * 311452661863030526130681 := rfl
  have hBridge15 : (q11EdgeS001G002082P01LogP4 * (q11EdgeS001G002082P01LogY ^ 2)) = N3.frac (1596341775341978784430983257644510143581636514471741100458345281360732091563907180289609665120346201) (2930624897195392272178020844912144428608145697220819548616460712108350251563888902347687468087372957558456485133197401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2930624897195392272178020844912144428608145697220819548616460712108350251563888902347687468087372957558456485133197401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2930624897195392272178020844912144428608145697220819548616460712108350251563888902347687468087372957558456485133197401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1596341775341978784430983257644510143581636514471741100458345281360732091563907180289609665120346201 : Int) * 2930624897195392272178020844912144428608145697220819548616460712108350251563888902347687468087372957558456485133197401 = (1596341775341978784430983257644510143581636514471741100458345281360732091563907180289609665120346201 : Int) * 2930624897195392272178020844912144428608145697220819548616460712108350251563888902347687468087372957558456485133197401 := rfl
  have hBridge19 : (q11EdgeS001G002082P01LogP4 * (q11EdgeS001G002082P01LogY ^ 2)) = q11EdgeS001G002082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P01LogY ^ 2) 4 q11EdgeS001G002082P01LogP4 q11EdgeS001G002082P01LogP5 q11EdgeS001G002082P01LogP4_exact hBridge19
theorem q11EdgeS001G002082P01LogP6_exact : (q11EdgeS001G002082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P01LogP6 := by
  have hBridge1 : q11EdgeS001G002082P01LogP6 = N3.frac (110598962971108475139332870655578693905427412729418174284391305717408709833727964839830062724737132864450986612263012241) (912750925153575107026893167485879246450319875718745928049477278240161186231544399063003090355472804245773178884417631559045245980554295560081) := rfl
  have hBridge2 : q11EdgeS001G002082P01LogP5 = N3.frac (1596341775341978784430983257644510143581636514471741100458345281360732091563907180289609665120346201) (2930624897195392272178020844912144428608145697220819548616460712108350251563888902347687468087372957558456485133197401) := rfl
  have hBridge3 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hInt4 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge8 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge10 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge9.trans hBridge8
  have hInt11 : (2930624897195392272178020844912144428608145697220819548616460712108350251563888902347687468087372957558456485133197401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (912750925153575107026893167485879246450319875718745928049477278240161186231544399063003090355472804245773178884417631559045245980554295560081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1596341775341978784430983257644510143581636514471741100458345281360732091563907180289609665120346201 : Int) * (69282759293457218041 : Int) * (912750925153575107026893167485879246450319875718745928049477278240161186231544399063003090355472804245773178884417631559045245980554295560081 : Int) = (110598962971108475139332870655578693905427412729418174284391305717408709833727964839830062724737132864450986612263012241 : Int) * 2930624897195392272178020844912144428608145697220819548616460712108350251563888902347687468087372957558456485133197401 * 311452661863030526130681 := rfl
  have hBridge15 : (q11EdgeS001G002082P01LogP5 * (q11EdgeS001G002082P01LogY ^ 2)) = N3.frac (110598962971108475139332870655578693905427412729418174284391305717408709833727964839830062724737132864450986612263012241) (912750925153575107026893167485879246450319875718745928049477278240161186231544399063003090355472804245773178884417631559045245980554295560081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (912750925153575107026893167485879246450319875718745928049477278240161186231544399063003090355472804245773178884417631559045245980554295560081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (912750925153575107026893167485879246450319875718745928049477278240161186231544399063003090355472804245773178884417631559045245980554295560081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110598962971108475139332870655578693905427412729418174284391305717408709833727964839830062724737132864450986612263012241 : Int) * 912750925153575107026893167485879246450319875718745928049477278240161186231544399063003090355472804245773178884417631559045245980554295560081 = (110598962971108475139332870655578693905427412729418174284391305717408709833727964839830062724737132864450986612263012241 : Int) * 912750925153575107026893167485879246450319875718745928049477278240161186231544399063003090355472804245773178884417631559045245980554295560081 := rfl
  have hBridge19 : (q11EdgeS001G002082P01LogP5 * (q11EdgeS001G002082P01LogY ^ 2)) = q11EdgeS001G002082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P01LogY ^ 2) 5 q11EdgeS001G002082P01LogP5 q11EdgeS001G002082P01LogP6 q11EdgeS001G002082P01LogP5_exact hBridge19
def q11EdgeS001G002082P01LogPositive : QI := ⟨((778523564121 : Rat) / 549755813888), ((389261782061 : Rat) / 274877906944)⟩
theorem q11EdgeS001G002082P01LogPositive_exact : logPos q11EdgeS001G002082P01LogArgument q11EdgeS001G002082P01LogK = q11EdgeS001G002082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082P01LogArgument q11EdgeS001G002082P01LogK q11EdgeS001G002082P01LogDown q11EdgeS001G002082P01LogUp q11EdgeS001G002082P01LogY q11EdgeS001G002082P01LogH0 q11EdgeS001G002082P01LogP6 q11EdgeS001G002082P01LogPositive
    q11EdgeS001G002082P01LogDown_exact q11EdgeS001G002082P01LogUp_exact q11EdgeS001G002082P01LogY_exact q11EdgeS001G002082P01LogH0_exact q11EdgeS001G002082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P01LogDown = N3.frac (283201533515) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G002082P01LogUp = N3.frac (1132806134061) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082P01LogY = N3.frac (8323626571) (558079440459) := rfl
  have hBridge7 : q11EdgeS001G002082P01LogH0 = N3.frac (376124753157958084151411485065274712598422111600297393864819892929127289168359388093029197485333757138336338855999939684) (376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795) := rfl
  have hBridge8 : q11EdgeS001G002082P01LogP6 = N3.frac (110598962971108475139332870655578693905427412729418174284391305717408709833727964839830062724737132864450986612263012241) (912750925153575107026893167485879246450319875718745928049477278240161186231544399063003090355472804245773178884417631559045245980554295560081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (283201533515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283201533514 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (558079440459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558079440458 rfl
  have hInt15 : (0 : Int) * 558079440459 ≤ (8323626571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8323626571 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G002082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8323626571 : Int) * (376124753157958084151411485065274712598422111600297393864819892929127289168359388093029197485333757138336338855999939684 : Int) * (209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905 : Int) = (3130721989396396069346942624243890267198614740790162719075267242914258923962956695208438848067730443719917272836660840728139743564 : Int) * 558079440459 * 376096861806742008262846008430391868338045364476671842072445791387238282284032409134619891737879529553335248925426999795 := rfl
  have hBridge21 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogH0) = N3.frac (3130721989396396069346942624243890267198614740790162719075267242914258923962956695208438848067730443719917272836660840728139743564) (209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3130721989396396069346942624243890267198614740790162719075267242914258923962956695208438848067730443719917272836660840728139743564 : Int) * (209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905 : Int) = (6261443978792792138693885248487780534397229481580325438150534485828517847925913390416877696135460887439834545673321681456279487128 : Int) * 1 * 209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogH0)) = N3.frac (6261443978792792138693885248487780534397229481580325438150534485828517847925913390416877696135460887439834545673321681456279487128) (209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (912750925153575107026893167485879246450319875718745928049477278240161186231544399063003090355472804245773178884417631559045245980554295560081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (509387525588141784372999577975689661642635078182684147983036952707703411034069993044496168553770082001872735187645505654545990697091760060838912496717179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8323626571 : Int) * (110598962971108475139332870655578693905427412729418174284391305717408709833727964839830062724737132864450986612263012241 : Int) * (509387525588141784372999577975689661642635078182684147983036952707703411034069993044496168553770082001872735187645505654545990697091760060838912496717179 : Int) = (920584466911363608993044009402481005972691373706368748843868382830807354438847080126563269220218658100901573492997683129685855611 : Int) * 558079440459 * 912750925153575107026893167485879246450319875718745928049477278240161186231544399063003090355472804245773178884417631559045245980554295560081 := rfl
  have hBridge31 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogP6) = N3.frac (920584466911363608993044009402481005972691373706368748843868382830807354438847080126563269220218658100901573492997683129685855611) (509387525588141784372999577975689661642635078182684147983036952707703411034069993044496168553770082001872735187645505654545990697091760060838912496717179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (558079440459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (8323626571 : Int) * (8323626571 : Int) * (311452661863030526130681 : Int) = (69282759293457218041 : Int) * 558079440459 * 558079440459 := rfl
  have hBridge36 : (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) = N3.frac (69282759293457218041) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G002082P01LogY ^ 2) = (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogY) := pow_two q11EdgeS001G002082P01LogY
  have hBridge38 : (q11EdgeS001G002082P01LogY ^ 2) = N3.frac (69282759293457218041) (311452661863030526130681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 311452661863030526130681 - (69282759293457218041 : Int) * 1) * (311452661863030526130681 : Int) = (311383379103737068912640 : Int) * 1 * 311452661863030526130681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G002082P01LogY ^ 2)) = N3.frac (311383379103737068912640) (311452661863030526130681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (509387525588141784372999577975689661642635078182684147983036952707703411034069993044496168553770082001872735187645505654545990697091760060838912496717179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (311452661863030526130681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (509274212145542493026170198489427909152626681667803316464448893536931833740917465445142199820125485075192463831495445703478284546603548414147332679925760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311383379103737068912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (920584466911363608993044009402481005972691373706368748843868382830807354438847080126563269220218658100901573492997683129685855611 : Int) * 311452661863030526130681 * (509274212145542493026170198489427909152626681667803316464448893536931833740917465445142199820125485075192463831495445703478284546603548414147332679925760 : Int) = (920584466911363608993044009402481005972691373706368748843868382830807354438847080126563269220218658100901573492997683129685855611 : Int) * 509387525588141784372999577975689661642635078182684147983036952707703411034069993044496168553770082001872735187645505654545990697091760060838912496717179 * (311383379103737068912640 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogP6) / ((1 : Rat) - (q11EdgeS001G002082P01LogY ^ 2))) = N3.frac (920584466911363608993044009402481005972691373706368748843868382830807354438847080126563269220218658100901573492997683129685855611) (509274212145542493026170198489427909152626681667803316464448893536931833740917465445142199820125485075192463831495445703478284546603548414147332679925760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (509274212145542493026170198489427909152626681667803316464448893536931833740917465445142199820125485075192463831495445703478284546603548414147332679925760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (254637106072771246513085099244713954576313340833901658232224446768465916870458732722571099910062742537596231915747722851739142273301774207073666339962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (920584466911363608993044009402481005972691373706368748843868382830807354438847080126563269220218658100901573492997683129685855611 : Int) * (254637106072771246513085099244713954576313340833901658232224446768465916870458732722571099910062742537596231915747722851739142273301774207073666339962880 : Int) = (920584466911363608993044009402481005972691373706368748843868382830807354438847080126563269220218658100901573492997683129685855611 : Int) * 1 * 509274212145542493026170198489427909152626681667803316464448893536931833740917465445142199820125485075192463831495445703478284546603548414147332679925760 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogP6) / ((1 : Rat) - (q11EdgeS001G002082P01LogY ^ 2)))) = N3.frac (920584466911363608993044009402481005972691373706368748843868382830807354438847080126563269220218658100901573492997683129685855611) (254637106072771246513085099244713954576313340833901658232224446768465916870458732722571099910062742537596231915747722851739142273301774207073666339962880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G002082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G002082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G002082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G002082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1132806134061 : Int) * 274877906944 - (283201533515 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G002082P01LogUp - q11EdgeS001G002082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132806134060 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (283201533515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1132806134060 : Int) = (1 : Int) * 1099511627776 * (283201533515 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G002082P01LogUp - q11EdgeS001G002082P01LogDown) / q11EdgeS001G002082P01LogDown) = N3.frac (1) (1132806134060) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (254637106072771246513085099244713954576313340833901658232224446768465916870458732722571099910062742537596231915747722851739142273301774207073666339962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6261443978792792138693885248487780534397229481580325438150534485828517847925913390416877696135460887439834545673321681456279487128 : Int) * 254637106072771246513085099244713954576313340833901658232224446768465916870458732722571099910062742537596231915747722851739142273301774207073666339962880 - (920584466911363608993044009402481005972691373706368748843868382830807354438847080126563269220218658100901573492997683129685855611 : Int) * 209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905) * (19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760 : Int) = (584912875255574340753469506231863794704666414768864935614207928872924059640965273728140906051894260593360627805902709706977537865453543896237425740067329 : Int) * 209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905 * 254637106072771246513085099244713954576313340833901658232224446768465916870458732722571099910062742537596231915747722851739142273301774207073666339962880 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogP6) / ((1 : Rat) - (q11EdgeS001G002082P01LogY ^ 2))))) = N3.frac (584912875255574340753469506231863794704666414768864935614207928872924059640965273728140906051894260593360627805902709706977537865453543896237425740067329) (19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G002082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1869874684105242345953707946953103494870770191594164627445343246571719703581363908733174771602137677707186685324914422949210544113563214678256254976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((584912875255574340753469506231863794704666414768864935614207928872924059640965273728140906051894260593360627805902709706977537865453543896237425740067329 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760) * (1869874684105242345953707946953103494870770191594164627445343246571719703581363908733174771602137677707186685324914422949210544113563214678256254976000000000000000000000 : Int) = (2647978369222591631771223565533269210938535546281948836318381837253796316950729031814837573685551594759893306280810335543678417198813304937318095784172120747596363458609 : Int) * 19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogP6) / ((1 : Rat) - (q11EdgeS001G002082P01LogY ^ 2))))) + ((q11EdgeS001G002082P01LogK : Rat) * L2.lo)) = N3.frac (2647978369222591631771223565533269210938535546281948836318381837253796316950729031814837573685551594759893306280810335543678417198813304937318095784172120747596363458609) (1869874684105242345953707946953103494870770191594164627445343246571719703581363908733174771602137677707186685324914422949210544113563214678256254976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (254637106072771246513085099244713954576313340833901658232224446768465916870458732722571099910062742537596231915747722851739142273301774207073666339962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6261443978792792138693885248487780534397229481580325438150534485828517847925913390416877696135460887439834545673321681456279487128 : Int) * 254637106072771246513085099244713954576313340833901658232224446768465916870458732722571099910062742537596231915747722851739142273301774207073666339962880 + (920584466911363608993044009402481005972691373706368748843868382830807354438847080126563269220218658100901573492997683129685855611 : Int) * 209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905) * (19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760 : Int) = (584912875255574340753611276239768144700451343546312917689127723344474840428287229459096850384477843043700118549362623380325076707771465539439397361831423 : Int) * 209891926195492427765099054983714690732199955268899736982351362198999381970377099400070429586726964948275489917543781063244707705905 * 254637106072771246513085099244713954576313340833901658232224446768465916870458732722571099910062742537596231915747722851739142273301774207073666339962880 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogP6) / ((1 : Rat) - (q11EdgeS001G002082P01LogY ^ 2))))) = N3.frac (584912875255574340753611276239768144700451343546312917689127723344474840428287229459096850384477843043700118549362623380325076707771465539439397361831423) (19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132806134060 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((584912875255574340753611276239768144700451343546312917689127723344474840428287229459096850384477843043700118549362623380325076707771465539439397361831423 : Int) * 1132806134060 + (1 : Int) * 19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760) * (19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760 : Int) = (584912875272882736760729721293209606678478103404672337247769398664325096360941686857246898692522202374996050263938909347574259613016011982484667654622719 : Int) * 19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760 * 1132806134060 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogP6) / ((1 : Rat) - (q11EdgeS001G002082P01LogY ^ 2))))) + ((q11EdgeS001G002082P01LogUp - q11EdgeS001G002082P01LogDown) / q11EdgeS001G002082P01LogDown)) = N3.frac (584912875272882736760729721293209606678478103404672337247769398664325096360941686857246898692522202374996050263938909347574259613016011982484667654622719) (19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G002082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1869874684105242345953707946953103494870770191594164627445343246571719703581363908733174771602137677707186685324914422949210544113563214678256254976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((584912875272882736760729721293209606678478103404672337247769398664325096360941686857246898692522202374996050263938909347574259613016011982484667654622719 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760) * (1869874684105242345953707946953103494870770191594164627445343246571719703581363908733174771602137677707186685324914422949210544113563214678256254976000000000000000000000 : Int) = (2647978369224242289047994570152538828394669082994547002845015455063074985553456824357433412598389442147294064246297421075999063624307271746153608882378055579968012687311 : Int) * 19607057167603385981507552641842974502376127244210427683881282401171875599025322419637974693074831175394909857512574659583913955044236613944672308177141760 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogP6) / ((1 : Rat) - (q11EdgeS001G002082P01LogY ^ 2))))) + ((q11EdgeS001G002082P01LogUp - q11EdgeS001G002082P01LogDown) / q11EdgeS001G002082P01LogDown)) + ((q11EdgeS001G002082P01LogK : Rat) * L2.hi)) = N3.frac (2647978369224242289047994570152538828394669082994547002845015455063074985553456824357433412598389442147294064246297421075999063624307271746153608882378055579968012687311) (1869874684105242345953707946953103494870770191594164627445343246571719703581363908733174771602137677707186685324914422949210544113563214678256254976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1869874684105242345953707946953103494870770191594164627445343246571719703581363908733174771602137677707186685324914422949210544113563214678256254976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557047128242 : Int) * 1869874684105242345953707946953103494870770191594164627445343246571719703581363908733174771602137677707186685324914422949210544113563214678256254976000000000000000000000 ≤ (2647978369222591631771223565533269210938535546281948836318381837253796316950729031814837573685551594759893306280810335543678417198813304937318095784172120747596363458609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1085146657421993099791969063905819449672788577223481978770029933319541878098589713454453064601029718763369638479748507896590190448233333001249027555699625793306790723584 rfl
  have hInt114 : (2647978369222591631771223565533269210938535546281948836318381837253796316950729031814837573685551594759893306280810335543678417198813304937318095784172120747596363458609 : Int) * 1099511627776 < ((1557047128242 : Int)+1) * 1869874684105242345953707946953103494870770191594164627445343246571719703581363908733174771602137677707186685324914422949210544113563214678256254976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784728026683249246161738883047284045197981614370682648675313313252177825482774195278721707001107958943817046845165915052620353665329881677007227420300374206693209276415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogP6) / ((1 : Rat) - (q11EdgeS001G002082P01LogY ^ 2))))) + ((q11EdgeS001G002082P01LogK : Rat) * L2.lo))) = N3.frac (1557047128242) 1099511627776 := root129_rdn_cert (1557047128242 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1869874684105242345953707946953103494870770191594164627445343246571719703581363908733174771602137677707186685324914422949210544113563214678256254976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557047128244 : Int)-1) * 1869874684105242345953707946953103494870770191594164627445343246571719703581363908733174771602137677707186685324914422949210544113563214678256254976000000000000000000000 < (2647978369224242289047994570152538828394669082994547002845015455063074985553456824357433412598389442147294064246297421075999063624307271746153608882378055579968012687311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030188842599537395970213342366925180894684349521362526368538718527120826862010464259902057459768305345086395502847495014806997184721343967569125384429367837137710350335 rfl
  have hInt118 : (2647978369224242289047994570152538828394669082994547002845015455063074985553456824357433412598389442147294064246297421075999063624307271746153608882378055579968012687311 : Int) * 1099511627776 ≤ (1557047128244 : Int) * 1869874684105242345953707946953103494870770191594164627445343246571719703581363908733174771602137677707186685324914422949210544113563214678256254976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 839685841505704949983494604586178313976085842072802101076804528044598876719353444473272714142369372362100289822066927934403546928841870710687129591570632162862289649664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogP6) / ((1 : Rat) - (q11EdgeS001G002082P01LogY ^ 2))))) + ((q11EdgeS001G002082P01LogUp - q11EdgeS001G002082P01LogDown) / q11EdgeS001G002082P01LogDown)) + ((q11EdgeS001G002082P01LogK : Rat) * L2.hi))) = N3.frac (1557047128244) 1099511627776 := root129_rup_cert (1557047128244 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G002082P01LogPositive.lo = N3.frac (778523564121) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G002082P01LogPositive.hi = N3.frac (389261782061) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557047128242 : Int) * 549755813888 = (778523564121 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogP6) / ((1 : Rat) - (q11EdgeS001G002082P01LogY ^ 2))))) + ((q11EdgeS001G002082P01LogK : Rat) * L2.lo))) = q11EdgeS001G002082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557047128244 : Int) * 274877906944 = (389261782061 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P01LogY * q11EdgeS001G002082P01LogP6) / ((1 : Rat) - (q11EdgeS001G002082P01LogY ^ 2))))) + ((q11EdgeS001G002082P01LogUp - q11EdgeS001G002082P01LogDown) / q11EdgeS001G002082P01LogDown)) + ((q11EdgeS001G002082P01LogK : Rat) * L2.hi))) = q11EdgeS001G002082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G002082P01LogValue : QI := ⟨((778523564121 : Rat) / 549755813888), ((389261782061 : Rat) / 274877906944)⟩
theorem q11EdgeS001G002082P01LogValue_exact : logI q11EdgeS001G002082P01LogArgument = q11EdgeS001G002082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082P01LogArgument q11EdgeS001G002082P01LogK q11EdgeS001G002082P01LogPositive q11EdgeS001G002082P01LogValue q11EdgeS001G002082P01LogK_exact q11EdgeS001G002082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P01LogArgument = N3.frac (1613239666251607524623178148582993680109889) (391456163173087632261411199182648006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391456163173087632261411199182648006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391456163173087632261411199182648006249999 rfl
  have hInt7 : (0 : Int) * 391456163173087632261411199182648006250000 < (1613239666251607524623178148582993680109889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1613239666251607524623178148582993680109888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P01LogPositive.lo = N3.frac (778523564121) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G002082P01LogPositive.hi = N3.frac (389261782061) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G002082P01LogValue.lo = N3.frac (778523564121) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G002082P01LogValue.hi = N3.frac (389261782061) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (778523564121 : Int) * 549755813888 = (778523564121 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G002082P01LogPositive.lo = q11EdgeS001G002082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (389261782061 : Int) * 274877906944 = (389261782061 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G002082P01LogPositive.hi = q11EdgeS001G002082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082P01AtanMagnitude : Rat := ((1269275964050265123167 : Rat) / 46671118862500000000)
def q11EdgeS001G002082P01AtanReduced : Rat := ((46671118862500000000 : Rat) / 1269275964050265123167)
def q11EdgeS001G002082P01AtanRatio : Rat := ((46671118862500000000 : Rat) / 1269275964050265123167)
def q11EdgeS001G002082P01AtanDown : Rat := ((20214452697 : Rat) / 549755813888)
def q11EdgeS001G002082P01AtanUp : Rat := ((40428905395 : Rat) / 1099511627776)
def q11EdgeS001G002082P01AtanIndex : Nat := 0
theorem q11EdgeS001G002082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082P01AtanArgument = q11EdgeS001G002082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082P01AtanArgument = N3.frac (1269275964050265123167) (46671118862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (46671118862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46671118862499999999 rfl
  have hInt5 : (0 : Int) * 46671118862500000000 ≤ (1269275964050265123167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269275964050265123167 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082P01AtanMagnitude = N3.frac (1269275964050265123167) (46671118862500000000) := rfl
  have hInt8 : (46671118862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46671118862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269275964050265123167 : Int) * 46671118862500000000 = (1269275964050265123167 : Int) * 46671118862500000000 := rfl
  have hBridge11 : q11EdgeS001G002082P01AtanArgument = q11EdgeS001G002082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082P01AtanMagnitude = q11EdgeS001G002082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G002082P01AtanMagnitude = N3.frac (1269275964050265123167) (46671118862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (46671118862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46671118862499999999 rfl
  have hInt5 : (1 : Int) * 46671118862500000000 < (1269275964050265123167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1222604845187765123166 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (46671118862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1269275964050265123167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269275964050265123167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 46671118862500000000 * (1269275964050265123167 : Int) = (46671118862500000000 : Int) * 1 * (1269275964050265123167 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082P01AtanMagnitude) = N3.frac (46671118862500000000) (1269275964050265123167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082P01AtanReduced = N3.frac (46671118862500000000) (1269275964050265123167) := rfl
  have hInt14 : (1269275964050265123167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269275964050265123167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (46671118862500000000 : Int) * 1269275964050265123167 = (46671118862500000000 : Int) * 1269275964050265123167 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082P01AtanMagnitude) = q11EdgeS001G002082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082P01AtanIndex_exact : atIdx q11EdgeS001G002082P01AtanReduced = q11EdgeS001G002082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G002082P01AtanReduced = N3.frac (46671118862500000000) (1269275964050265123167) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1269275964050265123167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269275964050265123166 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (46671118862500000000 : Int) * 8 < (1 : Int) * 1269275964050265123167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895907013150265123166 rfl
  have hBridge13 : q11EdgeS001G002082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082P01AtanIndex]
theorem q11EdgeS001G002082P01AtanRatio_exact : (q11EdgeS001G002082P01AtanReduced - (q11EdgeS001G002082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082P01AtanReduced * ((q11EdgeS001G002082P01AtanIndex : Rat) / 4)) = q11EdgeS001G002082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G002082P01AtanReduced = N3.frac (46671118862500000000) (1269275964050265123167) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1269275964050265123167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269275964050265123167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((46671118862500000000 : Int) * 1 - (0 : Int) * 1269275964050265123167) * (1269275964050265123167 : Int) = (46671118862500000000 : Int) * 1269275964050265123167 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082P01AtanReduced - ((q11EdgeS001G002082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (46671118862500000000) (1269275964050265123167) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1269275964050265123167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46671118862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1269275964050265123167 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082P01AtanReduced * ((q11EdgeS001G002082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082P01AtanReduced * ((q11EdgeS001G002082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1269275964050265123167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269275964050265123167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (46671118862500000000 : Int) * 1 * (1269275964050265123167 : Int) = (46671118862500000000 : Int) * 1269275964050265123167 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P01AtanReduced - ((q11EdgeS001G002082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P01AtanReduced * ((q11EdgeS001G002082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (46671118862500000000) (1269275964050265123167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082P01AtanRatio = N3.frac (46671118862500000000) (1269275964050265123167) := rfl
  have hInt35 : (1269275964050265123167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1269275964050265123167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (46671118862500000000 : Int) * 1269275964050265123167 = (46671118862500000000 : Int) * 1269275964050265123167 := rfl
  have hBridge38 : ((q11EdgeS001G002082P01AtanReduced - ((q11EdgeS001G002082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P01AtanReduced * ((q11EdgeS001G002082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082P01AtanDown_exact : rdn q11EdgeS001G002082P01AtanRatio = q11EdgeS001G002082P01AtanDown := by
  have hBridge1 : q11EdgeS001G002082P01AtanRatio = N3.frac (46671118862500000000) (1269275964050265123167) := rfl
  have hInt2 : 0 < (1269275964050265123167 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40428905394 : Int) * 1269275964050265123167 ≤ (46671118862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1168238799663599337202 rfl
  have hInt4 : (46671118862500000000 : Int) * 1099511627776 < ((40428905394 : Int)+1) * 1269275964050265123167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101037164386665785964 rfl
  have hBridge5 : (rdn q11EdgeS001G002082P01AtanRatio) = N3.frac (40428905394) 1099511627776 := root129_rdn_cert (40428905394 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40428905394 : Int) * 549755813888 = (20214452697 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082P01AtanRatio) = q11EdgeS001G002082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082P01AtanUp_exact : rup q11EdgeS001G002082P01AtanRatio = q11EdgeS001G002082P01AtanUp := by
  have hBridge1 : q11EdgeS001G002082P01AtanRatio = N3.frac (46671118862500000000) (1269275964050265123167) := rfl
  have hInt2 : 0 < (1269275964050265123167 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40428905395 : Int)-1) * 1269275964050265123167 < (46671118862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1168238799663599337201 rfl
  have hInt4 : (46671118862500000000 : Int) * 1099511627776 ≤ (40428905395 : Int) * 1269275964050265123167 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101037164386665785965 rfl
  have hBridge5 : (rup q11EdgeS001G002082P01AtanRatio) = N3.frac (40428905395) 1099511627776 := root129_rup_cert (40428905395 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P01AtanUp = N3.frac (40428905395) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40428905395 : Int) * 1099511627776 = (40428905395 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082P01AtanRatio) = q11EdgeS001G002082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082P01AtanH0 : Rat := ((970428242912311057422481655787678139703888057114310090836830023072360277871949891201123403767810100716363907394272409293 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G002082P01AtanH1 : Rat := ((3209720884015733929036351968869532634381846945783348486630953373169474020448993774607996337783849 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G002082P01AtanH2 : Rat := ((2123687139731860220098466168993858243142265304554869642625204241373885293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G002082P01AtanH3 : Rat := ((1003726941449336196951741120884548984763552027175 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G002082P01AtanH4 : Rat := ((3320868387059676975277703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G002082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P01AtanP1 : Rat := ((408624097839250573809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G002082P01AtanP2 : Rat := ((166973653334941425463210476584735756768481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G002082P01AtanP3 : Rat := ((68229458456914212900131825504781088686212029165244534815314129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G002082P01AtanP4 : Rat := ((27880200908017195813424699257775966113710496521020875246662516857520173603835047361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G002082P01AtanP5 : Rat := ((11392521943615581309696482626561065739019286926424670613190190995880380282996273158652716957703941168049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G002082P01AtanP6 : Rat := ((4655259001323782406115803115630572482934767671744693661757194861882838790498870881449556257646157753245045285178900947028641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G002082P01AtanH6_exact : hsum (-q11EdgeS001G002082P01AtanDown ^ 2) 6 0 = q11EdgeS001G002082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge8 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (-408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082P01AtanH5_exact : hsum (-q11EdgeS001G002082P01AtanDown ^ 2) 5 1 = q11EdgeS001G002082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge8 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (-408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-408624097839250573809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH6)) = q11EdgeS001G002082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P01AtanDown ^ 2) 5 0 q11EdgeS001G002082P01AtanH6 q11EdgeS001G002082P01AtanH5 q11EdgeS001G002082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_07d81a4408266f75 : q11EdgeS001G002082P01AtanH4 = N3.frac (3320868387059676975277703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanH4_exact : hsum (-q11EdgeS001G002082P01AtanDown ^ 2) 4 2 = q11EdgeS001G002082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge8 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (-408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P01AtanH4 = N3.frac (3320868387059676975277703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_07d81a4408266f75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-408624097839250573809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-408624097839250573809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH5) = N3.frac (-408624097839250573809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-408624097839250573809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320868387059676975277703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH5)) = N3.frac (3320868387059676975277703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320868387059676975277703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320868387059676975277703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH5)) = q11EdgeS001G002082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P01AtanDown ^ 2) 4 1 q11EdgeS001G002082P01AtanH5 q11EdgeS001G002082P01AtanH4 q11EdgeS001G002082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8ae52d27366c35f6 : q11EdgeS001G002082P01AtanH3 = N3.frac (1003726941449336196951741120884548984763552027175) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanH3_exact : hsum (-q11EdgeS001G002082P01AtanDown ^ 2) 3 3 = q11EdgeS001G002082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge8 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (-408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P01AtanH3 = N3.frac (1003726941449336196951741120884548984763552027175) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8ae52d27366c35f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P01AtanH4 = N3.frac (3320868387059676975277703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_07d81a4408266f75
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-408624097839250573809 : Int) * (3320868387059676975277703 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-150776316522794187613171658270798749985942303 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH4) = N3.frac (-150776316522794187613171658270798749985942303) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-150776316522794187613171658270798749985942303 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003726941449336196951741120884548984763552027175 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH4)) = N3.frac (1003726941449336196951741120884548984763552027175) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003726941449336196951741120884548984763552027175 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003726941449336196951741120884548984763552027175 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH4)) = q11EdgeS001G002082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P01AtanDown ^ 2) 3 2 q11EdgeS001G002082P01AtanH4 q11EdgeS001G002082P01AtanH3 q11EdgeS001G002082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ac7ee37a48a7713d : q11EdgeS001G002082P01AtanH2 = N3.frac (2123687139731860220098466168993858243142265304554869642625204241373885293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanH2_exact : hsum (-q11EdgeS001G002082P01AtanDown ^ 2) 2 4 = q11EdgeS001G002082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge8 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (-408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P01AtanH2 = N3.frac (2123687139731860220098466168993858243142265304554869642625204241373885293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ac7ee37a48a7713d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P01AtanH3 = N3.frac (1003726941449336196951741120884548984763552027175) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8ae52d27366c35f6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-408624097839250573809 : Int) * (1003726941449336196951741120884548984763552027175 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-410147015926685286287727317493119242535251774721883272970643911259575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH3) = N3.frac (-410147015926685286287727317493119242535251774721883272970643911259575) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-410147015926685286287727317493119242535251774721883272970643911259575 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123687139731860220098466168993858243142265304554869642625204241373885293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH3)) = N3.frac (2123687139731860220098466168993858243142265304554869642625204241373885293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123687139731860220098466168993858243142265304554869642625204241373885293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123687139731860220098466168993858243142265304554869642625204241373885293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH3)) = q11EdgeS001G002082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P01AtanDown ^ 2) 2 3 q11EdgeS001G002082P01AtanH3 q11EdgeS001G002082P01AtanH2 q11EdgeS001G002082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a92b019d725324ad : q11EdgeS001G002082P01AtanH1 = N3.frac (3209720884015733929036351968869532634381846945783348486630953373169474020448993774607996337783849) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanH1_exact : hsum (-q11EdgeS001G002082P01AtanDown ^ 2) 1 5 = q11EdgeS001G002082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge8 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (-408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P01AtanH1 = N3.frac (3209720884015733929036351968869532634381846945783348486630953373169474020448993774607996337783849) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a92b019d725324ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P01AtanH2 = N3.frac (2123687139731860220098466168993858243142265304554869642625204241373885293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ac7ee37a48a7713d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-408624097839250573809 : Int) * (2123687139731860220098466168993858243142265304554869642625204241373885293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-867789741565749855178714641506783489958884097362114390738223281470371341932559191657996091037 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH2) = N3.frac (-867789741565749855178714641506783489958884097362114390738223281470371341932559191657996091037) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-867789741565749855178714641506783489958884097362114390738223281470371341932559191657996091037 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3209720884015733929036351968869532634381846945783348486630953373169474020448993774607996337783849 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH2)) = N3.frac (3209720884015733929036351968869532634381846945783348486630953373169474020448993774607996337783849) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3209720884015733929036351968869532634381846945783348486630953373169474020448993774607996337783849 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3209720884015733929036351968869532634381846945783348486630953373169474020448993774607996337783849 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH2)) = q11EdgeS001G002082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P01AtanDown ^ 2) 1 4 q11EdgeS001G002082P01AtanH2 q11EdgeS001G002082P01AtanH1 q11EdgeS001G002082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ddb28e2fe5a17a6 : q11EdgeS001G002082P01AtanH0 = N3.frac (970428242912311057422481655787678139703888057114310090836830023072360277871949891201123403767810100716363907394272409293) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanH0_exact : hsum (-q11EdgeS001G002082P01AtanDown ^ 2) 0 6 = q11EdgeS001G002082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge8 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (-408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P01AtanH0 = N3.frac (970428242912311057422481655787678139703888057114310090836830023072360277871949891201123403767810100716363907394272409293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ddb28e2fe5a17a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P01AtanH1 = N3.frac (3209720884015733929036351968869532634381846945783348486630953373169474020448993774607996337783849) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a92b019d725324ad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-408624097839250573809 : Int) * (3209720884015733929036351968869532634381846945783348486630953373169474020448993774607996337783849 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-437189766848910368073892279860504453276718509958515061415926408254306577741378264124116752554220673111406286887536947 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH1) = N3.frac (-437189766848910368073892279860504453276718509958515061415926408254306577741378264124116752554220673111406286887536947) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-437189766848910368073892279860504453276718509958515061415926408254306577741378264124116752554220673111406286887536947 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970428242912311057422481655787678139703888057114310090836830023072360277871949891201123403767810100716363907394272409293 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH1)) = N3.frac (970428242912311057422481655787678139703888057114310090836830023072360277871949891201123403767810100716363907394272409293) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970428242912311057422481655787678139703888057114310090836830023072360277871949891201123403767810100716363907394272409293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970428242912311057422481655787678139703888057114310090836830023072360277871949891201123403767810100716363907394272409293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P01AtanDown ^ 2)) * q11EdgeS001G002082P01AtanH1)) = q11EdgeS001G002082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P01AtanDown ^ 2) 0 5 q11EdgeS001G002082P01AtanH1 q11EdgeS001G002082P01AtanH0 q11EdgeS001G002082P01AtanH1_exact hBridge33
theorem q11EdgeS001G002082P01AtanP0_exact : (q11EdgeS001G002082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G002082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f159001e9367719f : q11EdgeS001G002082P01AtanP1 = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanP1_exact : (q11EdgeS001G002082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G002082P01AtanP1 = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f159001e9367719f
  have hBridge2 : q11EdgeS001G002082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge10 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (408624097839250573809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P01AtanP0 * (q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (408624097839250573809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (408624097839250573809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P01AtanP0 * (q11EdgeS001G002082P01AtanDown ^ 2)) = q11EdgeS001G002082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P01AtanDown ^ 2) 0 q11EdgeS001G002082P01AtanP0 q11EdgeS001G002082P01AtanP1 q11EdgeS001G002082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e5db4de5e09be51 : q11EdgeS001G002082P01AtanP2 = N3.frac (166973653334941425463210476584735756768481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanP2_exact : (q11EdgeS001G002082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G002082P01AtanP2 = N3.frac (166973653334941425463210476584735756768481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e5db4de5e09be51
  have hBridge2 : q11EdgeS001G002082P01AtanP1 = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f159001e9367719f
  have hBridge3 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge10 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (408624097839250573809 : Int) * (408624097839250573809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (166973653334941425463210476584735756768481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P01AtanP1 * (q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (166973653334941425463210476584735756768481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166973653334941425463210476584735756768481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (166973653334941425463210476584735756768481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P01AtanP1 * (q11EdgeS001G002082P01AtanDown ^ 2)) = q11EdgeS001G002082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P01AtanDown ^ 2) 1 q11EdgeS001G002082P01AtanP1 q11EdgeS001G002082P01AtanP2 q11EdgeS001G002082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_09a3575ae796630b : q11EdgeS001G002082P01AtanP3 = N3.frac (68229458456914212900131825504781088686212029165244534815314129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanP3_exact : (q11EdgeS001G002082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G002082P01AtanP3 = N3.frac (68229458456914212900131825504781088686212029165244534815314129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_09a3575ae796630b
  have hBridge2 : q11EdgeS001G002082P01AtanP2 = N3.frac (166973653334941425463210476584735756768481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e5db4de5e09be51
  have hBridge3 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge10 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166973653334941425463210476584735756768481 : Int) * (408624097839250573809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (68229458456914212900131825504781088686212029165244534815314129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P01AtanP2 * (q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (68229458456914212900131825504781088686212029165244534815314129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68229458456914212900131825504781088686212029165244534815314129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (68229458456914212900131825504781088686212029165244534815314129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P01AtanP2 * (q11EdgeS001G002082P01AtanDown ^ 2)) = q11EdgeS001G002082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P01AtanDown ^ 2) 2 q11EdgeS001G002082P01AtanP2 q11EdgeS001G002082P01AtanP3 q11EdgeS001G002082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_754f2306be329229 : q11EdgeS001G002082P01AtanP4 = N3.frac (27880200908017195813424699257775966113710496521020875246662516857520173603835047361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanP4_exact : (q11EdgeS001G002082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G002082P01AtanP4 = N3.frac (27880200908017195813424699257775966113710496521020875246662516857520173603835047361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_754f2306be329229
  have hBridge2 : q11EdgeS001G002082P01AtanP3 = N3.frac (68229458456914212900131825504781088686212029165244534815314129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_09a3575ae796630b
  have hBridge3 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge10 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68229458456914212900131825504781088686212029165244534815314129 : Int) * (408624097839250573809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (27880200908017195813424699257775966113710496521020875246662516857520173603835047361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P01AtanP3 * (q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (27880200908017195813424699257775966113710496521020875246662516857520173603835047361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27880200908017195813424699257775966113710496521020875246662516857520173603835047361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (27880200908017195813424699257775966113710496521020875246662516857520173603835047361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P01AtanP3 * (q11EdgeS001G002082P01AtanDown ^ 2)) = q11EdgeS001G002082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P01AtanDown ^ 2) 3 q11EdgeS001G002082P01AtanP3 q11EdgeS001G002082P01AtanP4 q11EdgeS001G002082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_129c73035f406479 : q11EdgeS001G002082P01AtanP5 = N3.frac (11392521943615581309696482626561065739019286926424670613190190995880380282996273158652716957703941168049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanP5_exact : (q11EdgeS001G002082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G002082P01AtanP5 = N3.frac (11392521943615581309696482626561065739019286926424670613190190995880380282996273158652716957703941168049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_129c73035f406479
  have hBridge2 : q11EdgeS001G002082P01AtanP4 = N3.frac (27880200908017195813424699257775966113710496521020875246662516857520173603835047361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_754f2306be329229
  have hBridge3 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge10 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27880200908017195813424699257775966113710496521020875246662516857520173603835047361 : Int) * (408624097839250573809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (11392521943615581309696482626561065739019286926424670613190190995880380282996273158652716957703941168049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P01AtanP4 * (q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (11392521943615581309696482626561065739019286926424670613190190995880380282996273158652716957703941168049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11392521943615581309696482626561065739019286926424670613190190995880380282996273158652716957703941168049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (11392521943615581309696482626561065739019286926424670613190190995880380282996273158652716957703941168049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P01AtanP4 * (q11EdgeS001G002082P01AtanDown ^ 2)) = q11EdgeS001G002082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P01AtanDown ^ 2) 4 q11EdgeS001G002082P01AtanP4 q11EdgeS001G002082P01AtanP5 q11EdgeS001G002082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8a3e6bd7eacf6465 : q11EdgeS001G002082P01AtanP6 = N3.frac (4655259001323782406115803115630572482934767671744693661757194861882838790498870881449556257646157753245045285178900947028641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanP6_exact : (q11EdgeS001G002082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G002082P01AtanP6 = N3.frac (4655259001323782406115803115630572482934767671744693661757194861882838790498870881449556257646157753245045285178900947028641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8a3e6bd7eacf6465
  have hBridge2 : q11EdgeS001G002082P01AtanP5 = N3.frac (11392521943615581309696482626561065739019286926424670613190190995880380282996273158652716957703941168049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_129c73035f406479
  have hBridge3 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20214452697 : Int) * (20214452697 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (408624097839250573809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P01AtanDown ^ 2) = (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanDown) := pow_two q11EdgeS001G002082P01AtanDown
  have hBridge10 : (q11EdgeS001G002082P01AtanDown ^ 2) = N3.frac (408624097839250573809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11392521943615581309696482626561065739019286926424670613190190995880380282996273158652716957703941168049 : Int) * (408624097839250573809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4655259001323782406115803115630572482934767671744693661757194861882838790498870881449556257646157753245045285178900947028641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P01AtanP5 * (q11EdgeS001G002082P01AtanDown ^ 2)) = N3.frac (4655259001323782406115803115630572482934767671744693661757194861882838790498870881449556257646157753245045285178900947028641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4655259001323782406115803115630572482934767671744693661757194861882838790498870881449556257646157753245045285178900947028641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4655259001323782406115803115630572482934767671744693661757194861882838790498870881449556257646157753245045285178900947028641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P01AtanP5 * (q11EdgeS001G002082P01AtanDown ^ 2)) = q11EdgeS001G002082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P01AtanDown ^ 2) 5 q11EdgeS001G002082P01AtanP5 q11EdgeS001G002082P01AtanP6 q11EdgeS001G002082P01AtanP5_exact hBridge19
def q11EdgeS001G002082P01AtanSeries : QI := ⟨((77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767 : Rat) / (5005 * 2 ^ 507)), ((77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G002082P01AtanShifted : QI := ⟨((77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767 : Rat) / (5005 * 2 ^ 507)), ((77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G002082P01AtanPositive : QI := ⟨((61359173595205473967528433284098440076654355535110751169931254348588113427105162638021982963435031036694870617095771105950594393380598349880051477624499262132985215202219 : Rat) / (95462799072265625 * 2 ^ 507)), ((61359173595241852247261479299103549076462317263674667784191000722060416968204091944160562623685011948531154864036598808769353360112246396376224146245395086966443580443733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G002082P01AtanValue : QI := ⟨((1686698126297 : Rat) / 1099511627776), ((1686698126299 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fba6bf641603706f : q11EdgeS001G002082P01AtanSeries.lo = N3.frac (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03dca0586c65366f : q11EdgeS001G002082P01AtanSeries.hi = N3.frac (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanSeries_exact : atser q11EdgeS001G002082P01AtanRatio = q11EdgeS001G002082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082P01AtanRatio q11EdgeS001G002082P01AtanDown q11EdgeS001G002082P01AtanUp q11EdgeS001G002082P01AtanH0 q11EdgeS001G002082P01AtanP6 q11EdgeS001G002082P01AtanSeries
    q11EdgeS001G002082P01AtanDown_exact q11EdgeS001G002082P01AtanUp_exact q11EdgeS001G002082P01AtanH0_exact q11EdgeS001G002082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P01AtanDown = N3.frac (20214452697) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G002082P01AtanUp = N3.frac (40428905395) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082P01AtanH0 = N3.frac (970428242912311057422481655787678139703888057114310090836830023072360277871949891201123403767810100716363907394272409293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ddb28e2fe5a17a6
  have hBridge7 : q11EdgeS001G002082P01AtanP6 = N3.frac (4655259001323782406115803115630572482934767671744693661757194861882838790498870881449556257646157753245045285178900947028641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8a3e6bd7eacf6465
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (20214452697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20214452697 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (20214452697 : Int) * (970428242912311057422481655787678139703888057114310090836830023072360277871949891201123403767810100716363907394272409293 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (19616675812183737389216806175270256030505202717520455653010873646825645445184306898839405558724028852209744019859608146385571713221 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanH0) = N3.frac (19616675812183737389216806175270256030505202717520455653010873646825645445184306898839405558724028852209744019859608146385571713221) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20214452697 : Int) * (4655259001323782406115803115630572482934767671744693661757194861882838790498870881449556257646157753245045285178900947028641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (94103512874543059829548745585079428783314700837167933486346533434942093086616118464972749761828600466771766166871768376158966198694777 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanP6) = N3.frac (94103512874543059829548745585079428783314700837167933486346533434942093086616118464972749761828600466771766166871768376158966198694777) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (94103512874543059829548745585079428783314700837167933486346533434942093086616118464972749761828600466771766166871768376158966198694777 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (94103512874543059829548745585079428783314700837167933486346533434942093086616118464972749761828600466771766166871768376158966198694777 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanP6) / (13 : Rat)) = N3.frac (94103512874543059829548745585079428783314700837167933486346533434942093086616118464972749761828600466771766166871768376158966198694777) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((19616675812183737389216806175270256030505202717520455653010873646825645445184306898839405558724028852209744019859608146385571713221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (94103512874543059829548745585079428783314700837167933486346533434942093086616118464972749761828600466771766166871768376158966198694777 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanH0) - ((q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanP6) / (13 : Rat))) = N3.frac (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((19616675812183737389216806175270256030505202717520455653010873646825645445184306898839405558724028852209744019859608146385571713221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (94103512874543059829548745585079428783314700837167933486346533434942093086616118464972749761828600466771766166871768376158966198694777 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (77074094124165762577877922017072037761159466409516902787779681916515482259627471193076265441553978072074933415994544802070350704930949549557440185228536057 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanH0) + ((q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanP6) / (13 : Rat))) = N3.frac (77074094124165762577877922017072037761159466409516902787779681916515482259627471193076265441553978072074933415994544802070350704930949549557440185228536057) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40428905395 : Int) * 549755813888 - (20214452697 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G002082P01AtanUp - q11EdgeS001G002082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((77074094124165762577877922017072037761159466409516902787779681916515482259627471193076265441553978072074933415994544802070350704930949549557440185228536057 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanH0) + ((q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P01AtanUp - q11EdgeS001G002082P01AtanDown)) = N3.frac (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082P01AtanSeries.lo = N3.frac (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fba6bf641603706f
  have hBridge52 : q11EdgeS001G002082P01AtanSeries.hi = N3.frac (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03dca0586c65366f
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanH0) - ((q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanP6) / (13 : Rat))) = q11EdgeS001G002082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanH0) + ((q11EdgeS001G002082P01AtanDown * q11EdgeS001G002082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P01AtanUp - q11EdgeS001G002082P01AtanDown)) = q11EdgeS001G002082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1b2bae1b8865c83e : q11EdgeS001G002082P01AtanShifted.lo = N3.frac (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5413ce6489dacfb5 : q11EdgeS001G002082P01AtanShifted.hi = N3.frac (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanShifted_exact : atanS q11EdgeS001G002082P01AtanReduced = q11EdgeS001G002082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082P01AtanReduced q11EdgeS001G002082P01AtanRatio q11EdgeS001G002082P01AtanIndex q11EdgeS001G002082P01AtanSeries q11EdgeS001G002082P01AtanShifted
    q11EdgeS001G002082P01AtanIndex_exact q11EdgeS001G002082P01AtanRatio_exact q11EdgeS001G002082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P01AtanSeries.lo = N3.frac (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fba6bf641603706f
  have hBridge5 : q11EdgeS001G002082P01AtanSeries.hi = N3.frac (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03dca0586c65366f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082P01AtanSeries.lo) = N3.frac (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082P01AtanSeries.hi) = N3.frac (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082P01AtanShifted.lo = N3.frac (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b2bae1b8865c83e
  have hBridge17 : q11EdgeS001G002082P01AtanShifted.hi = N3.frac (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5413ce6489dacfb5
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082P01AtanSeries.lo) = q11EdgeS001G002082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082P01AtanSeries.hi) = q11EdgeS001G002082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9f2cd74b4616e623 : q11EdgeS001G002082P01AtanPositive.lo = N3.frac (61359173595205473967528433284098440076654355535110751169931254348588113427105162638021982963435031036694870617095771105950594393380598349880051477624499262132985215202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_569166e4be86b4aa : q11EdgeS001G002082P01AtanPositive.hi = N3.frac (61359173595241852247261479299103549076462317263674667784191000722060416968204091944160562623685011948531154864036598808769353360112246396376224146245395086966443580443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G002082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P01AtanPositive_exact : atanP q11EdgeS001G002082P01AtanMagnitude = q11EdgeS001G002082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082P01AtanMagnitude q11EdgeS001G002082P01AtanReduced q11EdgeS001G002082P01AtanShifted q11EdgeS001G002082P01AtanPositive
    q11EdgeS001G002082P01AtanReduced_exact q11EdgeS001G002082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P01AtanMagnitude = N3.frac (1269275964050265123167) (46671118862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46671118862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46671118862499999999 rfl
  have hInt7 : (1 : Int) * 46671118862500000000 < (1269275964050265123167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1222604845187765123166 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082P01AtanShifted.lo = N3.frac (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b2bae1b8865c83e
  have hBridge24 : q11EdgeS001G002082P01AtanShifted.hi = N3.frac (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5413ce6489dacfb5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (77074094126073032047400815219960818783512346946659448405948405135515736237035306343563683279530312550326004865659453712014520644822516580596849104657000697 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61359173595205473967528433284098440076654355535110751169931254348588113427105162638021982963435031036694870617095771105950594393380598349880051477624499262132985215202219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P01AtanShifted.hi) = N3.frac (61359173595205473967528433284098440076654355535110751169931254348588113427105162638021982963435031036694870617095771105950594393380598349880051477624499262132985215202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (77074094124165762505418217103673881692406932309005742624627362271896173475140640448170853764859566854045916099386522442656090756439687899915036212233557767 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61359173595241852247261479299103549076462317263674667784191000722060416968204091944160562623685011948531154864036598808769353360112246396376224146245395086966443580443733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P01AtanShifted.lo) = N3.frac (61359173595241852247261479299103549076462317263674667784191000722060416968204091944160562623685011948531154864036598808769353360112246396376224146245395086966443580443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082P01AtanPositive.lo = N3.frac (61359173595205473967528433284098440076654355535110751169931254348588113427105162638021982963435031036694870617095771105950594393380598349880051477624499262132985215202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f2cd74b4616e623
  have hBridge46 : q11EdgeS001G002082P01AtanPositive.hi = N3.frac (61359173595241852247261479299103549076462317263674667784191000722060416968204091944160562623685011948531154864036598808769353360112246396376224146245395086966443580443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_569166e4be86b4aa
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61359173595205473967528433284098440076654355535110751169931254348588113427105162638021982963435031036694870617095771105950594393380598349880051477624499262132985215202219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61359173595205473967528433284098440076654355535110751169931254348588113427105162638021982963435031036694870617095771105950594393380598349880051477624499262132985215202219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P01AtanShifted.hi) = q11EdgeS001G002082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61359173595241852247261479299103549076462317263674667784191000722060416968204091944160562623685011948531154864036598808769353360112246396376224146245395086966443580443733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61359173595241852247261479299103549076462317263674667784191000722060416968204091944160562623685011948531154864036598808769353360112246396376224146245395086966443580443733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P01AtanShifted.lo) = q11EdgeS001G002082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082P01AtanValue_exact : atanI q11EdgeS001G002082P01AtanArgument = q11EdgeS001G002082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082P01AtanArgument q11EdgeS001G002082P01AtanMagnitude q11EdgeS001G002082P01AtanPositive q11EdgeS001G002082P01AtanValue
    q11EdgeS001G002082P01AtanMagnitude_exact q11EdgeS001G002082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P01AtanArgument = N3.frac (1269275964050265123167) (46671118862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46671118862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46671118862499999999 rfl
  have hInt7 : (0 : Int) * 46671118862500000000 ≤ (1269275964050265123167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269275964050265123167 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P01AtanPositive.lo = N3.frac (61359173595205473967528433284098440076654355535110751169931254348588113427105162638021982963435031036694870617095771105950594393380598349880051477624499262132985215202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f2cd74b4616e623
  have hBridge10 : q11EdgeS001G002082P01AtanPositive.hi = N3.frac (61359173595241852247261479299103549076462317263674667784191000722060416968204091944160562623685011948531154864036598808769353360112246396376224146245395086966443580443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_569166e4be86b4aa
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1686698126297 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61359173595205473967528433284098440076654355535110751169931254348588113427105162638021982963435031036694870617095771105950594393380598349880051477624499262132985215202219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11988195130698993613503070247536912775124028837120698856802382781160249421386915755615710802233276667340850003554792402005786620025781502569796537267891749133473697234944 rfl
  have hInt13 : (61359173595205473967528433284098440076654355535110751169931254348588113427105162638021982963435031036694870617095771105950594393380598349880051477624499262132985215202219 : Int) * 1099511627776 < ((1686698126297 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28010144694789751648743058738356968467171609445217043504925823511127713593762977181861747235098633260735780499517566375829009202757803439402638229784908250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G002082P01AtanPositive.lo) = N3.frac (1686698126297) 1099511627776 := root129_rdn_cert (1686698126297 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1686698126299 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61359173595241852247261479299103549076462317263674667784191000722060416968204091944160562623685011948531154864036598808769353360112246396376224146245395086966443580443733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11988196870182343048234458596802303110851021957447384864519468214924963649416974092239808210943004312600035379490888643481164975379540789920367180173063023354471207927807 rfl
  have hInt17 : (61359173595241852247261479299103549076462317263674667784191000722060416968204091944160562623685011948531154864036598808769353360112246396376224146245395086966443580443733 : Int) * 1099511627776 ≤ (1686698126299 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28010142955306402214011670389091578131444616324890357497208738077362999365732918845237649826388905615476595123581470134353630847404044152052067586879736976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G002082P01AtanPositive.hi) = N3.frac (1686698126299) 1099511627776 := root129_rup_cert (1686698126299 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082P01AtanValue.lo = N3.frac (1686698126297) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G002082P01AtanValue.hi = N3.frac (1686698126299) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686698126297 : Int) * 1099511627776 = (1686698126297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082P01AtanPositive.lo) = q11EdgeS001G002082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686698126299 : Int) * 1099511627776 = (1686698126299 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082P01AtanPositive.hi) = q11EdgeS001G002082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082P01 : EV := ⟨⟨((-525365119237 : Rat) / 1099511627776), ((-525365119233 : Rat) / 1099511627776)⟩, ⟨((778523564121 : Rat) / 1099511627776), ((389261782061 : Rat) / 549755813888)⟩, ⟨((1686698126297 : Rat) / 1099511627776), ((1686698126299 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G002082P01AtU_exact : edge q11EdgeS001G002082P01U q11EdgeS001G002082Y = q11EdgeS001G002082P01 := by
  refine q11Edge082_exact q11EdgeS001G002082P01U q11EdgeS001G002082Y q11EdgeS001G002082P01LogArgument q11EdgeS001G002082P01AtanArgument q11EdgeS001G002082P01LogValue q11EdgeS001G002082P01AtanValue q11EdgeS001G002082P01
    q11EdgeS001G002082P01LogArgument_exact q11EdgeS001G002082P01AtanArgument_exact q11EdgeS001G002082P01LogValue_exact q11EdgeS001G002082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P01U = N3.frac (1269275964050265123167) (625664577208177602500) := rfl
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
  have hInt17 : 0 < (625664577208177602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625664577208177602499 rfl
  have hInt18 : (0 : Int) * 625664577208177602500 ≤ (1269275964050265123167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269275964050265123167 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082P01LogValue.lo = N3.frac (778523564121) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G002082P01LogValue.hi = N3.frac (389261782061) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (778523564121 : Int) * (1099511627776 : Int) = (778523564121 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.lo) = N3.frac (778523564121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (389261782061 : Int) * (549755813888 : Int) = (389261782061 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.hi) = N3.frac (389261782061) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082P01AtanValue.lo = N3.frac (1686698126297) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G002082P01AtanValue.hi = N3.frac (1686698126299) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((778523564121 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320988063655 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.lo) - (1 : Rat)) = N3.frac (-320988063655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137585095545589237068656017408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269275964050265123167 : Int) * (-320988063655 : Int) * (137585095545589237068656017408000 : Int) = (-81484486788865598594951082239077 : Int) * 625664577208177602500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.lo) - (1 : Rat))) = N3.frac (-81484486788865598594951082239077) (137585095545589237068656017408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (1686698126297 : Int) * (4299534235799663658395500544 : Int) = (492000554609770774857265625 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082P01AtanValue.lo) = N3.frac (492000554609770774857265625) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137585095545589237068656017408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137585095545589237068656017408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-81484486788865598594951082239077 : Int) * 4299534235799663658395500544 + (492000554609770774857265625 : Int) * 137585095545589237068656017408000) * (137585095545589237068656017408000 : Int) = (-65740469041352933799518582239077 : Int) * 137585095545589237068656017408000 * 4299534235799663658395500544 := rfl
  have hBridge57 : ((q11EdgeS001G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P01AtanValue.lo)) = N3.frac (-65740469041352933799518582239077) (137585095545589237068656017408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((389261782061 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160494031827 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.hi) - (1 : Rat)) = N3.frac (-160494031827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625664577208177602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343962738863973092671640043520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269275964050265123167 : Int) * (-160494031827 : Int) * (343962738863973092671640043520000 : Int) = (-203711216971529358505352573036109 : Int) * 625664577208177602500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.hi) - (1 : Rat))) = N3.frac (-203711216971529358505352573036109) (343962738863973092671640043520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (1686698126299 : Int) * (4299534235799663658395500544 : Int) = (492000554610354163843046875 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082P01AtanValue.hi) = N3.frac (492000554610354163843046875) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343962738863973092671640043520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343962738863973092671640043520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-203711216971529358505352573036109 : Int) * 4299534235799663658395500544 + (492000554610354163843046875 : Int) * 343962738863973092671640043520000) * (343962738863973092671640043520000 : Int) = (-164351172602701025397908823036109 : Int) * 343962738863973092671640043520000 * 4299534235799663658395500544 := rfl
  have hBridge77 : ((q11EdgeS001G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P01AtanValue.hi)) = N3.frac (-164351172602701025397908823036109) (343962738863973092671640043520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137585095545589237068656017408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-525365119237 : Int) * 137585095545589237068656017408000 ≤ (-65740469041352933799518582239077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126828602776484138044192611893248 rfl
  have hInt80 : (-65740469041352933799518582239077 : Int) * 1099511627776 < ((-525365119237 : Int)+1) * 137585095545589237068656017408000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10756492769105099024463405514751 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P01AtanValue.lo))) = N3.frac (-525365119237) 1099511627776 := root129_rdn_cert (-525365119237 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343962738863973092671640043520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-525365119233 : Int)-1) * 343962738863973092671640043520000 < (-164351172602701025397908823036109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34290568884854951349216048316415 rfl
  have hInt84 : (-164351172602701025397908823036109 : Int) * 1099511627776 ≤ (-525365119233 : Int) * 343962738863973092671640043520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 309672169979118141322423995203584 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P01AtanValue.hi))) = N3.frac (-525365119233) 1099511627776 := root129_rup_cert (-525365119233 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082P01.g.lo = N3.frac (-525365119237) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-525365119237 : Int) * 1099511627776 = (-525365119237 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P01AtanValue.lo))) = q11EdgeS001G002082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082P01.g.hi = N3.frac (-525365119233) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-525365119233 : Int) * 1099511627776 = (-525365119233 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P01AtanValue.hi))) = q11EdgeS001G002082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082P01.l.lo = N3.frac (778523564121) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (778523564121 : Int) * 1099511627776 = (778523564121 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.lo) = q11EdgeS001G002082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082P01.l.hi = N3.frac (389261782061) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (389261782061 : Int) * 549755813888 = (389261782061 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P01LogValue.hi) = q11EdgeS001G002082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082P01.a.lo = N3.frac (1686698126297) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1686698126297 : Int) * 1099511627776 = (1686698126297 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G002082P01AtanValue.lo = q11EdgeS001G002082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082P01.a.hi = N3.frac (1686698126299) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1686698126299 : Int) * 1099511627776 = (1686698126299 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G002082P01AtanValue.hi = q11EdgeS001G002082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082P01_exact : edge (q11EdgeS001G002082X - pinnedEdge 1) q11EdgeS001G002082Y = q11EdgeS001G002082P01 := by
  rw [q11EdgeS001G002082P01U_exact]
  exact q11EdgeS001G002082P01AtU_exact

end Li2Lean.P0.Q11Data
end
