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
def q11EdgeS001G002082P07U : Rat := ((200006882786032980323 : Rat) / 156416144302044400625)
def q11EdgeS001G002082P07LogArgument : Rat := ((40138890245278285910858152552457705184329 : Rat) / 24466010198317977016338199948915500390625)
def q11EdgeS001G002082P07AtanArgument : Rat := ((200006882786032980323 : Rat) / 11667779715625000000)
theorem q11EdgeS001G002082P07U_exact : q11EdgeS001G002082X - pinnedEdge 7 = q11EdgeS001G002082P07U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156416144302044400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 32 - (36 : Int) * 1251329154416355205000) * (156416144302044400625 : Int) = (200006882786032980323 : Int) * 1251329154416355205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G002082X - pinnedEdge 7) = N3.frac (200006882786032980323) (156416144302044400625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082P07U = N3.frac (200006882786032980323) (156416144302044400625) := rfl
  have hInt9 : (156416144302044400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156416144302044400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200006882786032980323 : Int) * 156416144302044400625 = (200006882786032980323 : Int) * 156416144302044400625 := rfl
  have hBridge12 : (q11EdgeS001G002082X - pinnedEdge 7) = q11EdgeS001G002082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082P07LogArgument_exact : q11EdgeS001G002082P07U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082P07LogArgument := by
  have hBridge1 : q11EdgeS001G002082P07U = N3.frac (200006882786032980323) (156416144302044400625) := rfl
  have hInt2 : (156416144302044400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156416144302044400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24466010198317977016338199948915500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200006882786032980323 : Int) * (200006882786032980323 : Int) * (24466010198317977016338199948915500390625 : Int) = (40002753161785935704989011927457705184329 : Int) * 156416144302044400625 * 156416144302044400625 := rfl
  have hBridge6 : (q11EdgeS001G002082P07U * q11EdgeS001G002082P07U) = N3.frac (40002753161785935704989011927457705184329) (24466010198317977016338199948915500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07U ^ 2) = (q11EdgeS001G002082P07U * q11EdgeS001G002082P07U) := pow_two q11EdgeS001G002082P07U
  have hBridge8 : (q11EdgeS001G002082P07U ^ 2) = N3.frac (40002753161785935704989011927457705184329) (24466010198317977016338199948915500390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt10 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62632986107694021161825791869223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18668447545000000 : Int) * (18668447545000000 : Int) * (62632986107694021161825791869223681 : Int) = (348510933740416527025000000000000 : Int) * 250265830883271041 * 250265830883271041 := rfl
  have hBridge14 : (q11EdgeS001G002082Y * q11EdgeS001G002082Y) = N3.frac (348510933740416527025000000000000) (62632986107694021161825791869223681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G002082Y ^ 2) = (q11EdgeS001G002082Y * q11EdgeS001G002082Y) := pow_two q11EdgeS001G002082Y
  have hBridge16 : (q11EdgeS001G002082Y ^ 2) = N3.frac (348510933740416527025000000000000) (62632986107694021161825791869223681) := hBridge15.trans hBridge14
  have hInt17 : (24466010198317977016338199948915500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62632986107694021161825791869223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24466010198317977016338199948915500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40002753161785935704989011927457705184329 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 24466010198317977016338199948915500390625) * (24466010198317977016338199948915500390625 : Int) = (40138890245278285910858152552457705184329 : Int) * 24466010198317977016338199948915500390625 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082P07U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (40138890245278285910858152552457705184329) (24466010198317977016338199948915500390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082P07LogArgument = N3.frac (40138890245278285910858152552457705184329) (24466010198317977016338199948915500390625) := rfl
  have hInt23 : (24466010198317977016338199948915500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24466010198317977016338199948915500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40138890245278285910858152552457705184329 : Int) * 24466010198317977016338199948915500390625 = (40138890245278285910858152552457705184329 : Int) * 24466010198317977016338199948915500390625 := rfl
  have hBridge26 : ((q11EdgeS001G002082P07U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082P07AtanArgument_exact : q11EdgeS001G002082P07U / q11EdgeS001G002082Y = q11EdgeS001G002082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G002082P07U = N3.frac (200006882786032980323) (156416144302044400625) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (156416144302044400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11667779715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200006882786032980323 : Int) * 250265830883271041 * (11667779715625000000 : Int) = (200006882786032980323 : Int) * 156416144302044400625 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082P07U / q11EdgeS001G002082Y) = N3.frac (200006882786032980323) (11667779715625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082P07AtanArgument = N3.frac (200006882786032980323) (11667779715625000000) := rfl
  have hInt10 : (11667779715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11667779715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200006882786032980323 : Int) * 11667779715625000000 = (200006882786032980323 : Int) * 11667779715625000000 := rfl
  have hBridge13 : (q11EdgeS001G002082P07U / q11EdgeS001G002082Y) = q11EdgeS001G002082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082P07LogK : Int := 1
def q11EdgeS001G002082P07LogDown : Rat := ((901928352701 : Rat) / 1099511627776)
def q11EdgeS001G002082P07LogUp : Rat := ((450964176351 : Rat) / 549755813888)
def q11EdgeS001G002082P07LogY : Rat := ((-197583275075 : Rat) / 2001439980477)
theorem q11EdgeS001G002082P07LogK_exact : logRed q11EdgeS001G002082P07LogArgument = q11EdgeS001G002082P07LogK := by
  have hBridge1 : q11EdgeS001G002082P07LogArgument = N3.frac (40138890245278285910858152552457705184329) (24466010198317977016338199948915500390625) := rfl
  have hInt2 : (24466010198317977016338199948915500390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12120255694997871304314247733934439027106 : Int) * 40138890245278285910858152552457705184329 + (19884468662555972509843175732402863863443 : Int) * 24466010198317977016338199948915500390625 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082P07LogArgument.num = (40138890245278285910858152552457705184329 : Int) ∧ q11EdgeS001G002082P07LogArgument.den = (24466010198317977016338199948915500390625 : Nat) := N3.canonical hInt2 (-12120255694997871304314247733934439027106) (19884468662555972509843175732402863863443) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40138890245278285910858152552457705184329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40138890245278285910858152552457705184329 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40138890245278285910858152552457705184329 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24466010198317977016338199948915500390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24466010198317977016338199948915500390625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24466010198317977016338199948915500390625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24466010198317977016338199948915500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24466010198317977016338199948915500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40138890245278285910858152552457705184329 : Int) * 1 * (24466010198317977016338199948915500390625 : Int) = (40138890245278285910858152552457705184329 : Int) * 24466010198317977016338199948915500390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082P07LogArgument / pow2z (0 : Int)) = N3.frac (40138890245278285910858152552457705184329) (24466010198317977016338199948915500390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24466010198317977016338199948915500390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24466010198317977016338199948915500390624 rfl
  have hInt41 : (4 : Int) * 24466010198317977016338199948915500390625 < (40138890245278285910858152552457705184329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22552629942562949667221657861711113990486 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G002082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G002082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40138890245278285910858152552457705184329 : Int) - (Nat.log2 24466010198317977016338199948915500390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G002082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G002082P07LogDown_exact : rdn (q11EdgeS001G002082P07LogArgument / pow2z q11EdgeS001G002082P07LogK) = q11EdgeS001G002082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G002082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P07LogArgument = N3.frac (40138890245278285910858152552457705184329) (24466010198317977016338199948915500390625) := rfl
  have hInt10 : (24466010198317977016338199948915500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48932020396635954032676399897831000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40138890245278285910858152552457705184329 : Int) * 1 * (48932020396635954032676399897831000781250 : Int) = (40138890245278285910858152552457705184329 : Int) * 24466010198317977016338199948915500390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P07LogArgument / pow2z q11EdgeS001G002082P07LogK) = N3.frac (40138890245278285910858152552457705184329) (48932020396635954032676399897831000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48932020396635954032676399897831000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901928352701 : Int) * 48932020396635954032676399897831000781250 ≤ (40138890245278285910858152552457705184329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38537377273390859943061419092036368666054 rfl
  have hInt18 : (40138890245278285910858152552457705184329 : Int) * 1099511627776 < ((901928352701 : Int)+1) * 48932020396635954032676399897831000781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10394643123245094089614980805794632115195 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082P07LogArgument / pow2z q11EdgeS001G002082P07LogK)) = N3.frac (901928352701) 1099511627776 := root129_rdn_cert (901928352701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P07LogDown = N3.frac (901928352701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901928352701 : Int) * 1099511627776 = (901928352701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082P07LogArgument / pow2z q11EdgeS001G002082P07LogK)) = q11EdgeS001G002082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P07LogUp_exact : rup (q11EdgeS001G002082P07LogArgument / pow2z q11EdgeS001G002082P07LogK) = q11EdgeS001G002082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G002082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P07LogArgument = N3.frac (40138890245278285910858152552457705184329) (24466010198317977016338199948915500390625) := rfl
  have hInt10 : (24466010198317977016338199948915500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48932020396635954032676399897831000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40138890245278285910858152552457705184329 : Int) * 1 * (48932020396635954032676399897831000781250 : Int) = (40138890245278285910858152552457705184329 : Int) * 24466010198317977016338199948915500390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P07LogArgument / pow2z q11EdgeS001G002082P07LogK) = N3.frac (40138890245278285910858152552457705184329) (48932020396635954032676399897831000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48932020396635954032676399897831000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901928352702 : Int)-1) * 48932020396635954032676399897831000781250 < (40138890245278285910858152552457705184329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38537377273390859943061419092036368666053 rfl
  have hInt18 : (40138890245278285910858152552457705184329 : Int) * 1099511627776 ≤ (901928352702 : Int) * 48932020396635954032676399897831000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10394643123245094089614980805794632115196 rfl
  have hBridge19 : (rup (q11EdgeS001G002082P07LogArgument / pow2z q11EdgeS001G002082P07LogK)) = N3.frac (901928352702) 1099511627776 := root129_rup_cert (901928352702 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P07LogUp = N3.frac (450964176351) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901928352702 : Int) * 549755813888 = (450964176351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082P07LogArgument / pow2z q11EdgeS001G002082P07LogK)) = q11EdgeS001G002082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P07LogY_exact : logCoordinate q11EdgeS001G002082P07LogDown = q11EdgeS001G002082P07LogY := by
  have hBridge1 : q11EdgeS001G002082P07LogDown = N3.frac (901928352701) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((901928352701 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197583275075 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082P07LogDown - (1 : Rat)) = N3.frac (-197583275075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((901928352701 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001439980477 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082P07LogDown + (1 : Rat)) = N3.frac (2001439980477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197583275075 : Int) * 1099511627776 * (2001439980477 : Int) = (-197583275075 : Int) * 1099511627776 * (2001439980477 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082P07LogDown - (1 : Rat)) / (q11EdgeS001G002082P07LogDown + (1 : Rat))) = N3.frac (-197583275075) (2001439980477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082P07LogDown = ((q11EdgeS001G002082P07LogDown - (1 : Rat)) / (q11EdgeS001G002082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082P07LogDown = N3.frac (-197583275075) (2001439980477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt23 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197583275075 : Int) * 2001439980477 = (-197583275075 : Int) * 2001439980477 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082P07LogDown = q11EdgeS001G002082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082P07LogH0 : Rat := ((11382436345342614248173856327100964848813116084754820043468166902575953238065093009967547052103387972625817927434501472905764 : Rat) / 11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139)
def q11EdgeS001G002082P07LogH1 : Rat := ((949646181427918100385329393012524968746877349073408807352265281799669741423565887755900884860188697 : Rat) / 2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091)
def q11EdgeS001G002082P07LogH2 : Rat := ((712006252434981230629843156402361357153913904171084081493012297825387263904 : Rat) / 3535233590904721842511296530447107745987516909428879519724069863703115428895)
def q11EdgeS001G002082P07LogH3 : Rat := ((25408002885125128679992096045552784619564150847393 : Rat) / 176507420806263573345760920460633272010686370864251)
def q11EdgeS001G002082P07LogH4 : Rat := ((4934970478363753733213716 : Rat) / 44063381949969515552622819)
def q11EdgeS001G002082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P07LogP1 : Rat := ((39039150589363116255625 : Rat) / 4005761995451774141147529)
def q11EdgeS001G002082P07LogP2 : Rat := ((1524055278738970547290448240041349120344140625 : Rat) / 16046129164205779395069174587330297455516942805841)
def q11EdgeS001G002082P07LogP3 : Rat := ((59497823533204450464688765421183512450089275250920329980158447265625 : Rat) / 64276974380085851682023573280856504472500307444161445813164906612783916889)
def q11EdgeS001G002082P07LogP4 : Rat := ((2322744492652121210315189948204402728923735696111411510263061177440734224118432769775390625 : Rat) / 257478261154375264401181865445771737237996008980515468048773294081704311536900912733820765823717281)
def q11EdgeS001G002082P07LogP5 : Rat := ((90677972029259990202721069121694083187308884147994454462666692930668722031588155801746517189577965641021728515625 : Rat) / 1031396633187203282403507813542211803501473750835950175560997842327283523505427540773110329907606846737215470811837807748649)
def q11EdgeS001G002082P07LogP6 : Rat := ((3539991005188337317427625825586929539645410984854803337637064768492746076752738113244590547877040577173379424500132527410984039306640625 : Rat) / 4131529435458212957131825623170638441606139486579756754152551304541580576818331224431057924495549982916679371515455188933877936215123665824859438321)
theorem q11EdgeS001G002082P07LogH6_exact : hsum (q11EdgeS001G002082P07LogY ^ 2) 6 0 = q11EdgeS001G002082P07LogH6 := by
  have hBridge1 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt2 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge6 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge8 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082P07LogH5_exact : hsum (q11EdgeS001G002082P07LogY ^ 2) 5 1 = q11EdgeS001G002082P07LogH5 := by
  have hBridge1 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt2 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge6 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge8 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39039150589363116255625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4005761995451774141147529 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH6)) = q11EdgeS001G002082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P07LogY ^ 2) 5 0 q11EdgeS001G002082P07LogH6 q11EdgeS001G002082P07LogH5 q11EdgeS001G002082P07LogH6_exact hBridge32
theorem q11EdgeS001G002082P07LogH4_exact : hsum (q11EdgeS001G002082P07LogY ^ 2) 4 2 = q11EdgeS001G002082P07LogH4 := by
  have hBridge1 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt2 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge6 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge8 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P07LogH4 = N3.frac (4934970478363753733213716) (44063381949969515552622819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44063381949969515552622819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39039150589363116255625 : Int) * (1 : Int) * (44063381949969515552622819 : Int) = (39039150589363116255625 : Int) * 4005761995451774141147529 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH5) = N3.frac (39039150589363116255625) (44063381949969515552622819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44063381949969515552622819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44063381949969515552622819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44063381949969515552622819 + (39039150589363116255625 : Int) * 9) * (44063381949969515552622819 : Int) = (4934970478363753733213716 : Int) * 9 * 44063381949969515552622819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH5)) = N3.frac (4934970478363753733213716) (44063381949969515552622819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44063381949969515552622819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44063381949969515552622819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4934970478363753733213716 : Int) * 44063381949969515552622819 = (4934970478363753733213716 : Int) * 44063381949969515552622819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH5)) = q11EdgeS001G002082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P07LogY ^ 2) 4 1 q11EdgeS001G002082P07LogH5 q11EdgeS001G002082P07LogH4 q11EdgeS001G002082P07LogH5_exact hBridge32
theorem q11EdgeS001G002082P07LogH3_exact : hsum (q11EdgeS001G002082P07LogY ^ 2) 3 3 = q11EdgeS001G002082P07LogH3 := by
  have hBridge1 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt2 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge6 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge8 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P07LogH3 = N3.frac (25408002885125128679992096045552784619564150847393) (176507420806263573345760920460633272010686370864251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P07LogH4 = N3.frac (4934970478363753733213716) (44063381949969515552622819) := rfl
  have hInt19 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44063381949969515552622819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176507420806263573345760920460633272010686370864251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39039150589363116255625 : Int) * (4934970478363753733213716 : Int) * (176507420806263573345760920460633272010686370864251 : Int) = (192657055658903916311964551176602903751812152500 : Int) * 4005761995451774141147529 * 44063381949969515552622819 := rfl
  have hBridge23 : ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH4) = N3.frac (192657055658903916311964551176602903751812152500) (176507420806263573345760920460633272010686370864251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176507420806263573345760920460633272010686370864251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176507420806263573345760920460633272010686370864251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176507420806263573345760920460633272010686370864251 + (192657055658903916311964551176602903751812152500 : Int) * 7) * (176507420806263573345760920460633272010686370864251 : Int) = (25408002885125128679992096045552784619564150847393 : Int) * 7 * 176507420806263573345760920460633272010686370864251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH4)) = N3.frac (25408002885125128679992096045552784619564150847393) (176507420806263573345760920460633272010686370864251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176507420806263573345760920460633272010686370864251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176507420806263573345760920460633272010686370864251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25408002885125128679992096045552784619564150847393 : Int) * 176507420806263573345760920460633272010686370864251 = (25408002885125128679992096045552784619564150847393 : Int) * 176507420806263573345760920460633272010686370864251 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH4)) = q11EdgeS001G002082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P07LogY ^ 2) 3 2 q11EdgeS001G002082P07LogH4 q11EdgeS001G002082P07LogH3 q11EdgeS001G002082P07LogH4_exact hBridge32
theorem q11EdgeS001G002082P07LogH2_exact : hsum (q11EdgeS001G002082P07LogY ^ 2) 2 4 = q11EdgeS001G002082P07LogH2 := by
  have hBridge1 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt2 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge6 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge8 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P07LogH2 = N3.frac (712006252434981230629843156402361357153913904171084081493012297825387263904) (3535233590904721842511296530447107745987516909428879519724069863703115428895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P07LogH3 = N3.frac (25408002885125128679992096045552784619564150847393) (176507420806263573345760920460633272010686370864251) := rfl
  have hInt19 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176507420806263573345760920460633272010686370864251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (707046718180944368502259306089421549197503381885775903944813972740623085779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39039150589363116255625 : Int) * (25408002885125128679992096045552784619564150847393 : Int) * (707046718180944368502259306089421549197503381885775903944813972740623085779 : Int) = (991906850807372425516770062587961591282104457061635509639665016952835625 : Int) * 4005761995451774141147529 * 176507420806263573345760920460633272010686370864251 := rfl
  have hBridge23 : ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH3) = N3.frac (991906850807372425516770062587961591282104457061635509639665016952835625) (707046718180944368502259306089421549197503381885775903944813972740623085779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (707046718180944368502259306089421549197503381885775903944813972740623085779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3535233590904721842511296530447107745987516909428879519724069863703115428895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 707046718180944368502259306089421549197503381885775903944813972740623085779 + (991906850807372425516770062587961591282104457061635509639665016952835625 : Int) * 5) * (3535233590904721842511296530447107745987516909428879519724069863703115428895 : Int) = (712006252434981230629843156402361357153913904171084081493012297825387263904 : Int) * 5 * 707046718180944368502259306089421549197503381885775903944813972740623085779 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH3)) = N3.frac (712006252434981230629843156402361357153913904171084081493012297825387263904) (3535233590904721842511296530447107745987516909428879519724069863703115428895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3535233590904721842511296530447107745987516909428879519724069863703115428895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3535233590904721842511296530447107745987516909428879519724069863703115428895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (712006252434981230629843156402361357153913904171084081493012297825387263904 : Int) * 3535233590904721842511296530447107745987516909428879519724069863703115428895 = (712006252434981230629843156402361357153913904171084081493012297825387263904 : Int) * 3535233590904721842511296530447107745987516909428879519724069863703115428895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH3)) = q11EdgeS001G002082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P07LogY ^ 2) 2 3 q11EdgeS001G002082P07LogH3 q11EdgeS001G002082P07LogH2 q11EdgeS001G002082P07LogH3_exact hBridge32
theorem q11EdgeS001G002082P07LogH1_exact : hsum (q11EdgeS001G002082P07LogY ^ 2) 1 5 = q11EdgeS001G002082P07LogH1 := by
  have hBridge1 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt2 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge6 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge8 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P07LogH1 = N3.frac (949646181427918100385329393012524968746877349073408807352265281799669741423565887755900884860188697) (2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P07LogH2 = N3.frac (712006252434981230629843156402361357153913904171084081493012297825387263904) (3535233590904721842511296530447107745987516909428879519724069863703115428895) := rfl
  have hInt19 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3535233590904721842511296530447107745987516909428879519724069863703115428895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39039150589363116255625 : Int) * (712006252434981230629843156402361357153913904171084081493012297825387263904 : Int) * (2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 : Int) = (5559223861875464247662553044695265540891982811518757840096536833420599121595874398558076839892000 : Int) * 4005761995451774141147529 * 3535233590904721842511296530447107745987516909428879519724069863703115428895 := rfl
  have hBridge23 : ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH2) = N3.frac (5559223861875464247662553044695265540891982811518757840096536833420599121595874398558076839892000) (2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 + (5559223861875464247662553044695265540891982811518757840096536833420599121595874398558076839892000 : Int) * 3) * (2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 : Int) = (949646181427918100385329393012524968746877349073408807352265281799669741423565887755900884860188697 : Int) * 3 * 2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH2)) = N3.frac (949646181427918100385329393012524968746877349073408807352265281799669741423565887755900884860188697) (2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (949646181427918100385329393012524968746877349073408807352265281799669741423565887755900884860188697 : Int) * 2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 = (949646181427918100385329393012524968746877349073408807352265281799669741423565887755900884860188697 : Int) * 2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH2)) = q11EdgeS001G002082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P07LogY ^ 2) 1 4 q11EdgeS001G002082P07LogH2 q11EdgeS001G002082P07LogH1 q11EdgeS001G002082P07LogH2_exact hBridge32
theorem q11EdgeS001G002082P07LogH0_exact : hsum (q11EdgeS001G002082P07LogY ^ 2) 0 6 = q11EdgeS001G002082P07LogH0 := by
  have hBridge1 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt2 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge6 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge8 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P07LogH0 = N3.frac (11382436345342614248173856327100964848813116084754820043468166902575953238065093009967547052103387972625817927434501472905764) (11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P07LogH1 = N3.frac (949646181427918100385329393012524968746877349073408807352265281799669741423565887755900884860188697) (2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091) := rfl
  have hInt19 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39039150589363116255625 : Int) * (949646181427918100385329393012524968746877349073408807352265281799669741423565887755900884860188697 : Int) * (11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 : Int) = (37073380283378141735270378136635010296904825559368112297190636975834479505390061463333423119712658516447748504285587670625 : Int) * 4005761995451774141147529 * 2832260872698127908413000519903489109617956098785670148536506234898747426905910040072028424060890091 := rfl
  have hBridge23 : ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH1) = N3.frac (37073380283378141735270378136635010296904825559368112297190636975834479505390061463333423119712658516447748504285587670625) (11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 + (37073380283378141735270378136635010296904825559368112297190636975834479505390061463333423119712658516447748504285587670625 : Int) * 1) * (11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 : Int) = (11382436345342614248173856327100964848813116084754820043468166902575953238065093009967547052103387972625817927434501472905764 : Int) * 1 * 11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH1)) = N3.frac (11382436345342614248173856327100964848813116084754820043468166902575953238065093009967547052103387972625817927434501472905764) (11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11382436345342614248173856327100964848813116084754820043468166902575953238065093009967547052103387972625817927434501472905764 : Int) * 11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 = (11382436345342614248173856327100964848813116084754820043468166902575953238065093009967547052103387972625817927434501472905764 : Int) * 11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P07LogY ^ 2) * q11EdgeS001G002082P07LogH1)) = q11EdgeS001G002082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P07LogY ^ 2) 0 5 q11EdgeS001G002082P07LogH1 q11EdgeS001G002082P07LogH0 q11EdgeS001G002082P07LogH1_exact hBridge32
theorem q11EdgeS001G002082P07LogP0_exact : (q11EdgeS001G002082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P07LogP0 := by
  have hBridge1 : q11EdgeS001G002082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082P07LogP1_exact : (q11EdgeS001G002082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P07LogP1 := by
  have hBridge1 : q11EdgeS001G002082P07LogP1 = N3.frac (39039150589363116255625) (4005761995451774141147529) := rfl
  have hBridge2 : q11EdgeS001G002082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt4 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge8 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge10 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39039150589363116255625 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 1 * 4005761995451774141147529 := rfl
  have hBridge15 : (q11EdgeS001G002082P07LogP0 * (q11EdgeS001G002082P07LogY ^ 2)) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39039150589363116255625 : Int) * 4005761995451774141147529 = (39039150589363116255625 : Int) * 4005761995451774141147529 := rfl
  have hBridge19 : (q11EdgeS001G002082P07LogP0 * (q11EdgeS001G002082P07LogY ^ 2)) = q11EdgeS001G002082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P07LogY ^ 2) 0 q11EdgeS001G002082P07LogP0 q11EdgeS001G002082P07LogP1 q11EdgeS001G002082P07LogP0_exact hBridge19
theorem q11EdgeS001G002082P07LogP2_exact : (q11EdgeS001G002082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P07LogP2 := by
  have hBridge1 : q11EdgeS001G002082P07LogP2 = N3.frac (1524055278738970547290448240041349120344140625) (16046129164205779395069174587330297455516942805841) := rfl
  have hBridge2 : q11EdgeS001G002082P07LogP1 = N3.frac (39039150589363116255625) (4005761995451774141147529) := rfl
  have hBridge3 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt4 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge8 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge10 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge9.trans hBridge8
  have hInt11 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16046129164205779395069174587330297455516942805841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39039150589363116255625 : Int) * (39039150589363116255625 : Int) * (16046129164205779395069174587330297455516942805841 : Int) = (1524055278738970547290448240041349120344140625 : Int) * 4005761995451774141147529 * 4005761995451774141147529 := rfl
  have hBridge15 : (q11EdgeS001G002082P07LogP1 * (q11EdgeS001G002082P07LogY ^ 2)) = N3.frac (1524055278738970547290448240041349120344140625) (16046129164205779395069174587330297455516942805841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16046129164205779395069174587330297455516942805841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16046129164205779395069174587330297455516942805841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1524055278738970547290448240041349120344140625 : Int) * 16046129164205779395069174587330297455516942805841 = (1524055278738970547290448240041349120344140625 : Int) * 16046129164205779395069174587330297455516942805841 := rfl
  have hBridge19 : (q11EdgeS001G002082P07LogP1 * (q11EdgeS001G002082P07LogY ^ 2)) = q11EdgeS001G002082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P07LogY ^ 2) 1 q11EdgeS001G002082P07LogP1 q11EdgeS001G002082P07LogP2 q11EdgeS001G002082P07LogP1_exact hBridge19
theorem q11EdgeS001G002082P07LogP3_exact : (q11EdgeS001G002082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P07LogP3 := by
  have hBridge1 : q11EdgeS001G002082P07LogP3 = N3.frac (59497823533204450464688765421183512450089275250920329980158447265625) (64276974380085851682023573280856504472500307444161445813164906612783916889) := rfl
  have hBridge2 : q11EdgeS001G002082P07LogP2 = N3.frac (1524055278738970547290448240041349120344140625) (16046129164205779395069174587330297455516942805841) := rfl
  have hBridge3 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt4 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge8 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge10 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge9.trans hBridge8
  have hInt11 : (16046129164205779395069174587330297455516942805841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64276974380085851682023573280856504472500307444161445813164906612783916889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1524055278738970547290448240041349120344140625 : Int) * (39039150589363116255625 : Int) * (64276974380085851682023573280856504472500307444161445813164906612783916889 : Int) = (59497823533204450464688765421183512450089275250920329980158447265625 : Int) * 16046129164205779395069174587330297455516942805841 * 4005761995451774141147529 := rfl
  have hBridge15 : (q11EdgeS001G002082P07LogP2 * (q11EdgeS001G002082P07LogY ^ 2)) = N3.frac (59497823533204450464688765421183512450089275250920329980158447265625) (64276974380085851682023573280856504472500307444161445813164906612783916889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64276974380085851682023573280856504472500307444161445813164906612783916889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64276974380085851682023573280856504472500307444161445813164906612783916889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59497823533204450464688765421183512450089275250920329980158447265625 : Int) * 64276974380085851682023573280856504472500307444161445813164906612783916889 = (59497823533204450464688765421183512450089275250920329980158447265625 : Int) * 64276974380085851682023573280856504472500307444161445813164906612783916889 := rfl
  have hBridge19 : (q11EdgeS001G002082P07LogP2 * (q11EdgeS001G002082P07LogY ^ 2)) = q11EdgeS001G002082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P07LogY ^ 2) 2 q11EdgeS001G002082P07LogP2 q11EdgeS001G002082P07LogP3 q11EdgeS001G002082P07LogP2_exact hBridge19
theorem q11EdgeS001G002082P07LogP4_exact : (q11EdgeS001G002082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P07LogP4 := by
  have hBridge1 : q11EdgeS001G002082P07LogP4 = N3.frac (2322744492652121210315189948204402728923735696111411510263061177440734224118432769775390625) (257478261154375264401181865445771737237996008980515468048773294081704311536900912733820765823717281) := rfl
  have hBridge2 : q11EdgeS001G002082P07LogP3 = N3.frac (59497823533204450464688765421183512450089275250920329980158447265625) (64276974380085851682023573280856504472500307444161445813164906612783916889) := rfl
  have hBridge3 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt4 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge8 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge10 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge9.trans hBridge8
  have hInt11 : (64276974380085851682023573280856504472500307444161445813164906612783916889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257478261154375264401181865445771737237996008980515468048773294081704311536900912733820765823717281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59497823533204450464688765421183512450089275250920329980158447265625 : Int) * (39039150589363116255625 : Int) * (257478261154375264401181865445771737237996008980515468048773294081704311536900912733820765823717281 : Int) = (2322744492652121210315189948204402728923735696111411510263061177440734224118432769775390625 : Int) * 64276974380085851682023573280856504472500307444161445813164906612783916889 * 4005761995451774141147529 := rfl
  have hBridge15 : (q11EdgeS001G002082P07LogP3 * (q11EdgeS001G002082P07LogY ^ 2)) = N3.frac (2322744492652121210315189948204402728923735696111411510263061177440734224118432769775390625) (257478261154375264401181865445771737237996008980515468048773294081704311536900912733820765823717281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257478261154375264401181865445771737237996008980515468048773294081704311536900912733820765823717281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257478261154375264401181865445771737237996008980515468048773294081704311536900912733820765823717281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2322744492652121210315189948204402728923735696111411510263061177440734224118432769775390625 : Int) * 257478261154375264401181865445771737237996008980515468048773294081704311536900912733820765823717281 = (2322744492652121210315189948204402728923735696111411510263061177440734224118432769775390625 : Int) * 257478261154375264401181865445771737237996008980515468048773294081704311536900912733820765823717281 := rfl
  have hBridge19 : (q11EdgeS001G002082P07LogP3 * (q11EdgeS001G002082P07LogY ^ 2)) = q11EdgeS001G002082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P07LogY ^ 2) 3 q11EdgeS001G002082P07LogP3 q11EdgeS001G002082P07LogP4 q11EdgeS001G002082P07LogP3_exact hBridge19
theorem q11EdgeS001G002082P07LogP5_exact : (q11EdgeS001G002082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P07LogP5 := by
  have hBridge1 : q11EdgeS001G002082P07LogP5 = N3.frac (90677972029259990202721069121694083187308884147994454462666692930668722031588155801746517189577965641021728515625) (1031396633187203282403507813542211803501473750835950175560997842327283523505427540773110329907606846737215470811837807748649) := rfl
  have hBridge2 : q11EdgeS001G002082P07LogP4 = N3.frac (2322744492652121210315189948204402728923735696111411510263061177440734224118432769775390625) (257478261154375264401181865445771737237996008980515468048773294081704311536900912733820765823717281) := rfl
  have hBridge3 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt4 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge8 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge10 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge9.trans hBridge8
  have hInt11 : (257478261154375264401181865445771737237996008980515468048773294081704311536900912733820765823717281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031396633187203282403507813542211803501473750835950175560997842327283523505427540773110329907606846737215470811837807748649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2322744492652121210315189948204402728923735696111411510263061177440734224118432769775390625 : Int) * (39039150589363116255625 : Int) * (1031396633187203282403507813542211803501473750835950175560997842327283523505427540773110329907606846737215470811837807748649 : Int) = (90677972029259990202721069121694083187308884147994454462666692930668722031588155801746517189577965641021728515625 : Int) * 257478261154375264401181865445771737237996008980515468048773294081704311536900912733820765823717281 * 4005761995451774141147529 := rfl
  have hBridge15 : (q11EdgeS001G002082P07LogP4 * (q11EdgeS001G002082P07LogY ^ 2)) = N3.frac (90677972029259990202721069121694083187308884147994454462666692930668722031588155801746517189577965641021728515625) (1031396633187203282403507813542211803501473750835950175560997842327283523505427540773110329907606846737215470811837807748649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1031396633187203282403507813542211803501473750835950175560997842327283523505427540773110329907606846737215470811837807748649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1031396633187203282403507813542211803501473750835950175560997842327283523505427540773110329907606846737215470811837807748649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90677972029259990202721069121694083187308884147994454462666692930668722031588155801746517189577965641021728515625 : Int) * 1031396633187203282403507813542211803501473750835950175560997842327283523505427540773110329907606846737215470811837807748649 = (90677972029259990202721069121694083187308884147994454462666692930668722031588155801746517189577965641021728515625 : Int) * 1031396633187203282403507813542211803501473750835950175560997842327283523505427540773110329907606846737215470811837807748649 := rfl
  have hBridge19 : (q11EdgeS001G002082P07LogP4 * (q11EdgeS001G002082P07LogY ^ 2)) = q11EdgeS001G002082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P07LogY ^ 2) 4 q11EdgeS001G002082P07LogP4 q11EdgeS001G002082P07LogP5 q11EdgeS001G002082P07LogP4_exact hBridge19
theorem q11EdgeS001G002082P07LogP6_exact : (q11EdgeS001G002082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P07LogP6 := by
  have hBridge1 : q11EdgeS001G002082P07LogP6 = N3.frac (3539991005188337317427625825586929539645410984854803337637064768492746076752738113244590547877040577173379424500132527410984039306640625) (4131529435458212957131825623170638441606139486579756754152551304541580576818331224431057924495549982916679371515455188933877936215123665824859438321) := rfl
  have hBridge2 : q11EdgeS001G002082P07LogP5 = N3.frac (90677972029259990202721069121694083187308884147994454462666692930668722031588155801746517189577965641021728515625) (1031396633187203282403507813542211803501473750835950175560997842327283523505427540773110329907606846737215470811837807748649) := rfl
  have hBridge3 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hInt4 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge8 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge10 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge9.trans hBridge8
  have hInt11 : (1031396633187203282403507813542211803501473750835950175560997842327283523505427540773110329907606846737215470811837807748649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4131529435458212957131825623170638441606139486579756754152551304541580576818331224431057924495549982916679371515455188933877936215123665824859438321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90677972029259990202721069121694083187308884147994454462666692930668722031588155801746517189577965641021728515625 : Int) * (39039150589363116255625 : Int) * (4131529435458212957131825623170638441606139486579756754152551304541580576818331224431057924495549982916679371515455188933877936215123665824859438321 : Int) = (3539991005188337317427625825586929539645410984854803337637064768492746076752738113244590547877040577173379424500132527410984039306640625 : Int) * 1031396633187203282403507813542211803501473750835950175560997842327283523505427540773110329907606846737215470811837807748649 * 4005761995451774141147529 := rfl
  have hBridge15 : (q11EdgeS001G002082P07LogP5 * (q11EdgeS001G002082P07LogY ^ 2)) = N3.frac (3539991005188337317427625825586929539645410984854803337637064768492746076752738113244590547877040577173379424500132527410984039306640625) (4131529435458212957131825623170638441606139486579756754152551304541580576818331224431057924495549982916679371515455188933877936215123665824859438321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4131529435458212957131825623170638441606139486579756754152551304541580576818331224431057924495549982916679371515455188933877936215123665824859438321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4131529435458212957131825623170638441606139486579756754152551304541580576818331224431057924495549982916679371515455188933877936215123665824859438321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3539991005188337317427625825586929539645410984854803337637064768492746076752738113244590547877040577173379424500132527410984039306640625 : Int) * 4131529435458212957131825623170638441606139486579756754152551304541580576818331224431057924495549982916679371515455188933877936215123665824859438321 = (3539991005188337317427625825586929539645410984854803337637064768492746076752738113244590547877040577173379424500132527410984039306640625 : Int) * 4131529435458212957131825623170638441606139486579756754152551304541580576818331224431057924495549982916679371515455188933877936215123665824859438321 := rfl
  have hBridge19 : (q11EdgeS001G002082P07LogP5 * (q11EdgeS001G002082P07LogY ^ 2)) = q11EdgeS001G002082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P07LogY ^ 2) 5 q11EdgeS001G002082P07LogP5 q11EdgeS001G002082P07LogP6 q11EdgeS001G002082P07LogP5_exact hBridge19
def q11EdgeS001G002082P07LogPositive : QI := ⟨((544325194479 : Rat) / 1099511627776), ((272162597241 : Rat) / 549755813888)⟩
theorem q11EdgeS001G002082P07LogPositive_exact : logPos q11EdgeS001G002082P07LogArgument q11EdgeS001G002082P07LogK = q11EdgeS001G002082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082P07LogArgument q11EdgeS001G002082P07LogK q11EdgeS001G002082P07LogDown q11EdgeS001G002082P07LogUp q11EdgeS001G002082P07LogY q11EdgeS001G002082P07LogH0 q11EdgeS001G002082P07LogP6 q11EdgeS001G002082P07LogPositive
    q11EdgeS001G002082P07LogDown_exact q11EdgeS001G002082P07LogUp_exact q11EdgeS001G002082P07LogY_exact q11EdgeS001G002082P07LogH0_exact q11EdgeS001G002082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P07LogDown = N3.frac (901928352701) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082P07LogUp = N3.frac (450964176351) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G002082P07LogY = N3.frac (-197583275075) (2001439980477) := rfl
  have hBridge7 : q11EdgeS001G002082P07LogH0 = N3.frac (11382436345342614248173856327100964848813116084754820043468166902575953238065093009967547052103387972625817927434501472905764) (11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139) := rfl
  have hBridge8 : q11EdgeS001G002082P07LogP6 = N3.frac (3539991005188337317427625825586929539645410984854803337637064768492746076752738113244590547877040577173379424500132527410984039306640625) (4131529435458212957131825623170638441606139486579756754152551304541580576818331224431057924495549982916679371515455188933877936215123665824859438321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (901928352701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901928352700 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001439980477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001439980476 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197583275075 : Int) * 1 < (0 : Int) * 2001439980477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197583275074 rfl
  have hBridge16 : q11EdgeS001G002082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G002082P07LogY) = N3.frac (197583275075) (2001439980477) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197583275075) (2001439980477))
  have hInt18 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197583275075 : Int) * (11382436345342614248173856327100964848813116084754820043468166902575953238065093009967547052103387972625817927434501472905764 : Int) * (22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303 : Int) = (-2248979051445507446116549371101119115020947702642018622580694278117675294716952232943877566018749063134773553603157493566632227965032300 : Int) * 2001439980477 * 11345362965059236106438585948964329838516211259195451931170976265600118758559702948504213628983675314109370178930215885235139 := rfl
  have hBridge22 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogH0) = N3.frac (-2248979051445507446116549371101119115020947702642018622580694278117675294716952232943877566018749063134773553603157493566632227965032300) (22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2248979051445507446116549371101119115020947702642018622580694278117675294716952232943877566018749063134773553603157493566632227965032300 : Int) * (22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303 : Int) = (-4497958102891014892233098742202238230041895405284037245161388556235350589433904465887755132037498126269547107206314987133264455930064600 : Int) * 1 * 22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogH0)) = N3.frac (-4497958102891014892233098742202238230041895405284037245161388556235350589433904465887755132037498126269547107206314987133264455930064600) (22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4131529435458212957131825623170638441606139486579756754152551304541580576818331224431057924495549982916679371515455188933877936215123665824859438321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8269008192643636572471229513154010961407817518543527161534491171641441911102003244601016077834829697882136444843561263243589003102298161000647346334451425659117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197583275075 : Int) * (3539991005188337317427625825586929539645410984854803337637064768492746076752738113244590547877040577173379424500132527410984039306640625 : Int) * (8269008192643636572471229513154010961407817518543527161534491171641441911102003244601016077834829697882136444843561263243589003102298161000647346334451425659117 : Int) = (699443016541153004371190184901116272556402356581993266795372268668693441225163317388642434976934265636584592798354879537399437014758586883544921875 : Int) * 2001439980477 * 4131529435458212957131825623170638441606139486579756754152551304541580576818331224431057924495549982916679371515455188933877936215123665824859438321 := rfl
  have hBridge32 : ((-q11EdgeS001G002082P07LogY) * q11EdgeS001G002082P07LogP6) = N3.frac (699443016541153004371190184901116272556402356581993266795372268668693441225163317388642434976934265636584592798354879537399437014758586883544921875) (8269008192643636572471229513154010961407817518543527161534491171641441911102003244601016077834829697882136444843561263243589003102298161000647346334451425659117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001439980477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197583275075 : Int) * (-197583275075 : Int) * (4005761995451774141147529 : Int) = (39039150589363116255625 : Int) * 2001439980477 * 2001439980477 := rfl
  have hBridge37 : (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) = N3.frac (39039150589363116255625) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G002082P07LogY ^ 2) = (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogY) := pow_two q11EdgeS001G002082P07LogY
  have hBridge39 : (q11EdgeS001G002082P07LogY ^ 2) = N3.frac (39039150589363116255625) (4005761995451774141147529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4005761995451774141147529 - (39039150589363116255625 : Int) * 1) * (4005761995451774141147529 : Int) = (3966722844862411024891904 : Int) * 1 * 4005761995451774141147529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G002082P07LogY ^ 2)) = N3.frac (3966722844862411024891904) (4005761995451774141147529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8269008192643636572471229513154010961407817518543527161534491171641441911102003244601016077834829697882136444843561263243589003102298161000647346334451425659117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4005761995451774141147529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8188420515087200813076391931668675906515771394966353004096396260811756641507021790615265192254020613366939042727388731913421320511496756311263971088011983060992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3966722844862411024891904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (699443016541153004371190184901116272556402356581993266795372268668693441225163317388642434976934265636584592798354879537399437014758586883544921875 : Int) * 4005761995451774141147529 * (8188420515087200813076391931668675906515771394966353004096396260811756641507021790615265192254020613366939042727388731913421320511496756311263971088011983060992 : Int) = (699443016541153004371190184901116272556402356581993266795372268668693441225163317388642434976934265636584592798354879537399437014758586883544921875 : Int) * 8269008192643636572471229513154010961407817518543527161534491171641441911102003244601016077834829697882136444843561263243589003102298161000647346334451425659117 * (3966722844862411024891904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G002082P07LogY) * q11EdgeS001G002082P07LogP6) / ((1 : Rat) - (q11EdgeS001G002082P07LogY ^ 2))) = N3.frac (699443016541153004371190184901116272556402356581993266795372268668693441225163317388642434976934265636584592798354879537399437014758586883544921875) (8188420515087200813076391931668675906515771394966353004096396260811756641507021790615265192254020613366939042727388731913421320511496756311263971088011983060992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8188420515087200813076391931668675906515771394966353004096396260811756641507021790615265192254020613366939042727388731913421320511496756311263971088011983060992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4094210257543600406538195965834337953257885697483176502048198130405878320753510895307632596127010306683469521363694365956710660255748378155631985544005991530496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (699443016541153004371190184901116272556402356581993266795372268668693441225163317388642434976934265636584592798354879537399437014758586883544921875 : Int) * (4094210257543600406538195965834337953257885697483176502048198130405878320753510895307632596127010306683469521363694365956710660255748378155631985544005991530496 : Int) = (699443016541153004371190184901116272556402356581993266795372268668693441225163317388642434976934265636584592798354879537399437014758586883544921875 : Int) * 1 * 8188420515087200813076391931668675906515771394966353004096396260811756641507021790615265192254020613366939042727388731913421320511496756311263971088011983060992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G002082P07LogY) * q11EdgeS001G002082P07LogP6) / ((1 : Rat) - (q11EdgeS001G002082P07LogY ^ 2)))) = N3.frac (699443016541153004371190184901116272556402356581993266795372268668693441225163317388642434976934265636584592798354879537399437014758586883544921875) (4094210257543600406538195965834337953257885697483176502048198130405878320753510895307632596127010306683469521363694365956710660255748378155631985544005991530496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G002082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G002082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G002082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G002082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((450964176351 : Int) * 1099511627776 - (901928352701 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G002082P07LogUp - q11EdgeS001G002082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901928352701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901928352701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (901928352701 : Int) = (1 : Int) * 1099511627776 * (901928352701 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G002082P07LogUp - q11EdgeS001G002082P07LogDown) / q11EdgeS001G002082P07LogDown) = N3.frac (1) (901928352701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4094210257543600406538195965834337953257885697483176502048198130405878320753510895307632596127010306683469521363694365956710660255748378155631985544005991530496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (45036312832979604471920155624177717485836742672314941522530179434464661528288619848383958557397113373518164735000638025523817262813232159711951840984065906835456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4497958102891014892233098742202238230041895405284037245161388556235350589433904465887755132037498126269547107206314987133264455930064600 : Int) * 4094210257543600406538195965834337953257885697483176502048198130405878320753510895307632596127010306683469521363694365956710660255748378155631985544005991530496 - (699443016541153004371190184901116272556402356581993266795372268668693441225163317388642434976934265636584592798354879537399437014758586883544921875 : Int) * 22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303) * (45036312832979604471920155624177717485836742672314941522530179434464661528288619848383958557397113373518164735000638025523817262813232159711951840984065906835456 : Int) = (-8921076580993583809582110328554177759251576063411296683236250277828334059260139257175380938988409658437483942146192845558500013703363944507802037142718362639825 : Int) * 22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303 * 4094210257543600406538195965834337953257885697483176502048198130405878320753510895307632596127010306683469521363694365956710660255748378155631985544005991530496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P07LogY) * q11EdgeS001G002082P07LogP6) / ((1 : Rat) - (q11EdgeS001G002082P07LogY ^ 2))))) = N3.frac (-8921076580993583809582110328554177759251576063411296683236250277828334059260139257175380938988409658437483942146192845558500013703363944507802037142718362639825) (45036312832979604471920155624177717485836742672314941522530179434464661528288619848383958557397113373518164735000638025523817262813232159711951840984065906835456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G002082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (45036312832979604471920155624177717485836742672314941522530179434464661528288619848383958557397113373518164735000638025523817262813232159711951840984065906835456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (21474987427224924312553479969109400504034396492154570351853456227524119152206716465179423598002011000403482787609404576074513083845726089340186996929200128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8921076580993583809582110328554177759251576063411296683236250277828334059260139257175380938988409658437483942146192845558500013703363944507802037142718362639825 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 45036312832979604471920155624177717485836742672314941522530179434464661528288619848383958557397113373518164735000638025523817262813232159711951840984065906835456) * (21474987427224924312553479969109400504034396492154570351853456227524119152206716465179423598002011000403482787609404576074513083845726089340186996929200128000000000000000000000 : Int) = (10631426182747798992113259885590245897289198324247901580699561802182323116721846003548495689292674502562499153505422661993032461998604104237922803536872568516797836486711552251 : Int) * 45036312832979604471920155624177717485836742672314941522530179434464661528288619848383958557397113373518164735000638025523817262813232159711951840984065906835456 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P07LogY) * q11EdgeS001G002082P07LogP6) / ((1 : Rat) - (q11EdgeS001G002082P07LogY ^ 2))))) + ((q11EdgeS001G002082P07LogK : Rat) * L2.lo)) = N3.frac (10631426182747798992113259885590245897289198324247901580699561802182323116721846003548495689292674502562499153505422661993032461998604104237922803536872568516797836486711552251) (21474987427224924312553479969109400504034396492154570351853456227524119152206716465179423598002011000403482787609404576074513083845726089340186996929200128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4094210257543600406538195965834337953257885697483176502048198130405878320753510895307632596127010306683469521363694365956710660255748378155631985544005991530496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15012104277659868157306718541392572495278914224104980507510059811488220509429539949461319519132371124506054911666879341841272420937744053237317280328021968945152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4497958102891014892233098742202238230041895405284037245161388556235350589433904465887755132037498126269547107206314987133264455930064600 : Int) * 4094210257543600406538195965834337953257885697483176502048198130405878320753510895307632596127010306683469521363694365956710660255748378155631985544005991530496 + (699443016541153004371190184901116272556402356581993266795372268668693441225163317388642434976934265636584592798354879537399437014758586883544921875 : Int) * 22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303) * (15012104277659868157306718541392572495278914224104980507510059811488220509429539949461319519132371124506054911666879341841272420937744053237317280328021968945152 : Int) = (-2973692193659398687739401654152670525061250501805018610463815475319611956449809333822809115335286508289330462767395994838978735451180385631159116077093458119525 : Int) * 22707063031292636346018976955694654830369274425252152899850030684771732054820613345893192661945324442022764693560857278090411872714381303 * 4094210257543600406538195965834337953257885697483176502048198130405878320753510895307632596127010306683469521363694365956710660255748378155631985544005991530496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P07LogY) * q11EdgeS001G002082P07LogP6) / ((1 : Rat) - (q11EdgeS001G002082P07LogY ^ 2))))) = N3.frac (-2973692193659398687739401654152670525061250501805018610463815475319611956449809333822809115335286508289330462767395994838978735451180385631159116077093458119525) (15012104277659868157306718541392572495278914224104980507510059811488220509429539949461319519132371124506054911666879341841272420937744053237317280328021968945152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15012104277659868157306718541392572495278914224104980507510059811488220509429539949461319519132371124506054911666879341841272420937744053237317280328021968945152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901928352701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15012104277659868157306718541392572495278914224104980507510059811488220509429539949461319519132371124506054911666879341841272420937744053237317280328021968945152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2973692193659398687739401654152670525061250501805018610463815475319611956449809333822809115335286508289330462767395994838978735451180385631159116077093458119525 : Int) * 901928352701 + (1 : Int) * 15012104277659868157306718541392572495278914224104980507510059811488220509429539949461319519132371124506054911666879341841272420937744053237317280328021968945152) * (15012104277659868157306718541392572495278914224104980507510059811488220509429539949461319519132371124506054911666879341841272420937744053237317280328021968945152 : Int) = (-2973692193642754234515702454543194694307955793161444089075492114336836925820144723791751295436872018963748407988755402208135455443479581991781472139769278204773 : Int) * 15012104277659868157306718541392572495278914224104980507510059811488220509429539949461319519132371124506054911666879341841272420937744053237317280328021968945152 * 901928352701 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P07LogY) * q11EdgeS001G002082P07LogP6) / ((1 : Rat) - (q11EdgeS001G002082P07LogY ^ 2))))) + ((q11EdgeS001G002082P07LogUp - q11EdgeS001G002082P07LogDown) / q11EdgeS001G002082P07LogDown)) = N3.frac (-2973692193642754234515702454543194694307955793161444089075492114336836925820144723791751295436872018963748407988755402208135455443479581991781472139769278204773) (15012104277659868157306718541392572495278914224104980507510059811488220509429539949461319519132371124506054911666879341841272420937744053237317280328021968945152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G002082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15012104277659868157306718541392572495278914224104980507510059811488220509429539949461319519132371124506054911666879341841272420937744053237317280328021968945152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7158329142408308104184493323036466834678132164051523450617818742508039717402238821726474532667337000134494262536468192024837694615242029780062332309733376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2973692193642754234515702454543194694307955793161444089075492114336836925820144723791751295436872018963748407988755402208135455443479581991781472139769278204773 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15012104277659868157306718541392572495278914224104980507510059811488220509429539949461319519132371124506054911666879341841272420937744053237317280328021968945152) * (7158329142408308104184493323036466834678132164051523450617818742508039717402238821726474532667337000134494262536468192024837694615242029780062332309733376000000000000000000000 : Int) = (3543808727592982174235716894999015910592312126738910266441163716325823706341058104080887881278609139091582759461327854593852969146287032917141870064605576355514139846923219543 : Int) * 15012104277659868157306718541392572495278914224104980507510059811488220509429539949461319519132371124506054911666879341841272420937744053237317280328021968945152 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P07LogY) * q11EdgeS001G002082P07LogP6) / ((1 : Rat) - (q11EdgeS001G002082P07LogY ^ 2))))) + ((q11EdgeS001G002082P07LogUp - q11EdgeS001G002082P07LogDown) / q11EdgeS001G002082P07LogDown)) + ((q11EdgeS001G002082P07LogK : Rat) * L2.hi)) = N3.frac (3543808727592982174235716894999015910592312126738910266441163716325823706341058104080887881278609139091582759461327854593852969146287032917141870064605576355514139846923219543) (7158329142408308104184493323036466834678132164051523450617818742508039717402238821726474532667337000134494262536468192024837694615242029780062332309733376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21474987427224924312553479969109400504034396492154570351853456227524119152206716465179423598002011000403482787609404576074513083845726089340186996929200128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544325194479 : Int) * 21474987427224924312553479969109400504034396492154570351853456227524119152206716465179423598002011000403482787609404576074513083845726089340186996929200128000000000000000000000 ≤ (10631426182747798992113259885590245897289198324247901580699561802182323116721846003548495689292674502562499153505422661993032461998604104237922803536872568516797836486711552251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15131732592974197685349451290928660618469813445898602772018369011941002462405585878741122757301411610951170169686285902939174077371465812142372378674785882619303808880686923776 rfl
  have hInt115 : (10631426182747798992113259885590245897289198324247901580699561802182323116721846003548495689292674502562499153505422661993032461998604104237922803536872568516797836486711552251 : Int) * 1099511627776 < ((544325194479 : Int)+1) * 21474987427224924312553479969109400504034396492154570351853456227524119152206716465179423598002011000403482787609404576074513083845726089340186996929200128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6343254834250726627204028678180739885564583046255967579835087215583116689801130586438300840700599389452312617923118673135339006474260277197814618254414245380696191119313076223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P07LogY) * q11EdgeS001G002082P07LogP6) / ((1 : Rat) - (q11EdgeS001G002082P07LogY ^ 2))))) + ((q11EdgeS001G002082P07LogK : Rat) * L2.lo))) = N3.frac (544325194479) 1099511627776 := root129_rdn_cert (544325194479 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7158329142408308104184493323036466834678132164051523450617818742508039717402238821726474532667337000134494262536468192024837694615242029780062332309733376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544325194482 : Int)-1) * 7158329142408308104184493323036466834678132164051523450617818742508039717402238821726474532667337000134494262536468192024837694615242029780062332309733376000000000000000000000 < (3543808727592982174235716894999015910592312126738910266441163716325823706341058104080887881278609139091582759461327854593852969146287032917141870064605576355514139846923219543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2142943267671993972401690532195221546996742449245397649420348462020282299101924535353570417280441183800733348106886165743456302330328597461093721601311720475052585014544826367 rfl
  have hInt119 : (3543808727592982174235716894999015910592312126738910266441163716325823706341058104080887881278609139091582759461327854593852969146287032917141870064605576355514139846923219543 : Int) * 1099511627776 ≤ (544325194482 : Int) * 7158329142408308104184493323036466834678132164051523450617818742508039717402238821726474532667337000134494262536468192024837694615242029780062332309733376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5015385874736314131782802790841245287681389714806125801197470280487757418300314286372904115386895816333760914429582026281381392284913432318968610708421655524947414985455173632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P07LogY) * q11EdgeS001G002082P07LogP6) / ((1 : Rat) - (q11EdgeS001G002082P07LogY ^ 2))))) + ((q11EdgeS001G002082P07LogUp - q11EdgeS001G002082P07LogDown) / q11EdgeS001G002082P07LogDown)) + ((q11EdgeS001G002082P07LogK : Rat) * L2.hi))) = N3.frac (544325194482) 1099511627776 := root129_rup_cert (544325194482 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G002082P07LogPositive.lo = N3.frac (544325194479) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G002082P07LogPositive.hi = N3.frac (272162597241) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544325194479 : Int) * 1099511627776 = (544325194479 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P07LogY) * q11EdgeS001G002082P07LogP6) / ((1 : Rat) - (q11EdgeS001G002082P07LogY ^ 2))))) + ((q11EdgeS001G002082P07LogK : Rat) * L2.lo))) = q11EdgeS001G002082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544325194482 : Int) * 549755813888 = (272162597241 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G002082P07LogY * q11EdgeS001G002082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P07LogY) * q11EdgeS001G002082P07LogP6) / ((1 : Rat) - (q11EdgeS001G002082P07LogY ^ 2))))) + ((q11EdgeS001G002082P07LogUp - q11EdgeS001G002082P07LogDown) / q11EdgeS001G002082P07LogDown)) + ((q11EdgeS001G002082P07LogK : Rat) * L2.hi))) = q11EdgeS001G002082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G002082P07LogValue : QI := ⟨((544325194479 : Rat) / 1099511627776), ((272162597241 : Rat) / 549755813888)⟩
theorem q11EdgeS001G002082P07LogValue_exact : logI q11EdgeS001G002082P07LogArgument = q11EdgeS001G002082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082P07LogArgument q11EdgeS001G002082P07LogK q11EdgeS001G002082P07LogPositive q11EdgeS001G002082P07LogValue q11EdgeS001G002082P07LogK_exact q11EdgeS001G002082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P07LogArgument = N3.frac (40138890245278285910858152552457705184329) (24466010198317977016338199948915500390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24466010198317977016338199948915500390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24466010198317977016338199948915500390624 rfl
  have hInt7 : (0 : Int) * 24466010198317977016338199948915500390625 < (40138890245278285910858152552457705184329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40138890245278285910858152552457705184328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P07LogPositive.lo = N3.frac (544325194479) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G002082P07LogPositive.hi = N3.frac (272162597241) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G002082P07LogValue.lo = N3.frac (544325194479) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G002082P07LogValue.hi = N3.frac (272162597241) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544325194479 : Int) * 1099511627776 = (544325194479 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G002082P07LogPositive.lo = q11EdgeS001G002082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272162597241 : Int) * 549755813888 = (272162597241 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G002082P07LogPositive.hi = q11EdgeS001G002082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082P07AtanMagnitude : Rat := ((200006882786032980323 : Rat) / 11667779715625000000)
def q11EdgeS001G002082P07AtanReduced : Rat := ((11667779715625000000 : Rat) / 200006882786032980323)
def q11EdgeS001G002082P07AtanRatio : Rat := ((11667779715625000000 : Rat) / 200006882786032980323)
def q11EdgeS001G002082P07AtanDown : Rat := ((16035522489 : Rat) / 274877906944)
def q11EdgeS001G002082P07AtanUp : Rat := ((64142089957 : Rat) / 1099511627776)
def q11EdgeS001G002082P07AtanIndex : Nat := 0
theorem q11EdgeS001G002082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082P07AtanArgument = q11EdgeS001G002082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082P07AtanArgument = N3.frac (200006882786032980323) (11667779715625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11667779715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11667779715624999999 rfl
  have hInt5 : (0 : Int) * 11667779715625000000 ≤ (200006882786032980323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200006882786032980323 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082P07AtanMagnitude = N3.frac (200006882786032980323) (11667779715625000000) := rfl
  have hInt8 : (11667779715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11667779715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200006882786032980323 : Int) * 11667779715625000000 = (200006882786032980323 : Int) * 11667779715625000000 := rfl
  have hBridge11 : q11EdgeS001G002082P07AtanArgument = q11EdgeS001G002082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082P07AtanMagnitude = q11EdgeS001G002082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G002082P07AtanMagnitude = N3.frac (200006882786032980323) (11667779715625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11667779715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11667779715624999999 rfl
  have hInt5 : (1 : Int) * 11667779715625000000 < (200006882786032980323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188339103070407980322 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11667779715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200006882786032980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200006882786032980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11667779715625000000 * (200006882786032980323 : Int) = (11667779715625000000 : Int) * 1 * (200006882786032980323 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082P07AtanMagnitude) = N3.frac (11667779715625000000) (200006882786032980323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082P07AtanReduced = N3.frac (11667779715625000000) (200006882786032980323) := rfl
  have hInt14 : (200006882786032980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (200006882786032980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11667779715625000000 : Int) * 200006882786032980323 = (11667779715625000000 : Int) * 200006882786032980323 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082P07AtanMagnitude) = q11EdgeS001G002082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082P07AtanIndex_exact : atIdx q11EdgeS001G002082P07AtanReduced = q11EdgeS001G002082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G002082P07AtanReduced = N3.frac (11667779715625000000) (200006882786032980323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (200006882786032980323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200006882786032980322 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11667779715625000000 : Int) * 8 < (1 : Int) * 200006882786032980323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106664645061032980322 rfl
  have hBridge13 : q11EdgeS001G002082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082P07AtanIndex]
theorem q11EdgeS001G002082P07AtanRatio_exact : (q11EdgeS001G002082P07AtanReduced - (q11EdgeS001G002082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082P07AtanReduced * ((q11EdgeS001G002082P07AtanIndex : Rat) / 4)) = q11EdgeS001G002082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G002082P07AtanReduced = N3.frac (11667779715625000000) (200006882786032980323) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (200006882786032980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200006882786032980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11667779715625000000 : Int) * 1 - (0 : Int) * 200006882786032980323) * (200006882786032980323 : Int) = (11667779715625000000 : Int) * 200006882786032980323 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082P07AtanReduced - ((q11EdgeS001G002082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (11667779715625000000) (200006882786032980323) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (200006882786032980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11667779715625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 200006882786032980323 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082P07AtanReduced * ((q11EdgeS001G002082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082P07AtanReduced * ((q11EdgeS001G002082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (200006882786032980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200006882786032980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11667779715625000000 : Int) * 1 * (200006882786032980323 : Int) = (11667779715625000000 : Int) * 200006882786032980323 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P07AtanReduced - ((q11EdgeS001G002082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P07AtanReduced * ((q11EdgeS001G002082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11667779715625000000) (200006882786032980323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082P07AtanRatio = N3.frac (11667779715625000000) (200006882786032980323) := rfl
  have hInt35 : (200006882786032980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (200006882786032980323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11667779715625000000 : Int) * 200006882786032980323 = (11667779715625000000 : Int) * 200006882786032980323 := rfl
  have hBridge38 : ((q11EdgeS001G002082P07AtanReduced - ((q11EdgeS001G002082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P07AtanReduced * ((q11EdgeS001G002082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082P07AtanDown_exact : rdn q11EdgeS001G002082P07AtanRatio = q11EdgeS001G002082P07AtanDown := by
  have hBridge1 : q11EdgeS001G002082P07AtanRatio = N3.frac (11667779715625000000) (200006882786032980323) := rfl
  have hInt2 : 0 < (200006882786032980323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64142089956 : Int) * 200006882786032980323 ≤ (11667779715625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177762806939356064212 rfl
  have hInt4 : (11667779715625000000 : Int) * 1099511627776 < ((64142089956 : Int)+1) * 200006882786032980323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22244075846676916110 rfl
  have hBridge5 : (rdn q11EdgeS001G002082P07AtanRatio) = N3.frac (64142089956) 1099511627776 := root129_rdn_cert (64142089956 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64142089956 : Int) * 274877906944 = (16035522489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082P07AtanRatio) = q11EdgeS001G002082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082P07AtanUp_exact : rup q11EdgeS001G002082P07AtanRatio = q11EdgeS001G002082P07AtanUp := by
  have hBridge1 : q11EdgeS001G002082P07AtanRatio = N3.frac (11667779715625000000) (200006882786032980323) := rfl
  have hInt2 : 0 < (200006882786032980323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64142089957 : Int)-1) * 200006882786032980323 < (11667779715625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177762806939356064211 rfl
  have hInt4 : (11667779715625000000 : Int) * 1099511627776 ≤ (64142089957 : Int) * 200006882786032980323 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22244075846676916111 rfl
  have hBridge5 : (rup q11EdgeS001G002082P07AtanRatio) = N3.frac (64142089957) 1099511627776 := root129_rup_cert (64142089957 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P07AtanUp = N3.frac (64142089957) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64142089957 : Int) * 1099511627776 = (64142089957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082P07AtanRatio) = q11EdgeS001G002082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082P07AtanH0 : Rat := ((135291061475035642815240078398016536333746687757184257834106554620389914292457624658151904855520240892234874330120651 : Rat) / (55 * 2 ^ 380))
def q11EdgeS001G002082P07AtanH1 : Rat := ((1788940212318190957313225439505374864365257221777564490335407537699090521284526911512010778447 : Rat) / (165 * 2 ^ 304))
def q11EdgeS001G002082P07AtanH2 : Rat := ((4733446785942315443301578077589447550799164573182781807171189438398891 : Rat) / (55 * 2 ^ 228))
def q11EdgeS001G002082P07AtanH3 : Rat := ((62633137170267136717300674276630384846140318375 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G002082P07AtanH4 : Rat := ((828822259151600534814407 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G002082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P07AtanP1 : Rat := ((257137981495224755121 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G002082P07AtanP2 : Rat := ((66119941527438548591314259486654415724641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G002082P07AtanP3 : Rat := ((17001948300947836337881536749417676566002722884609670990636561 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G002082P07AtanP4 : Rat := ((4371846667591892706158086439544733730530484619798505405956602256329709405134578881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G002082P07AtanP5 : Rat := ((1124167827511204117814871566060055756388698406513648354170437705839318993897093059140441667392683199601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G002082P07AtanP6 : Rat := ((289066246028103018827944832399707466859374646206036386393003699104154088477311611522578769488202087600347613650535989906721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G002082P07AtanH6_exact : hsum (-q11EdgeS001G002082P07AtanDown ^ 2) 6 0 = q11EdgeS001G002082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge8 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (-257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082P07AtanH5_exact : hsum (-q11EdgeS001G002082P07AtanDown ^ 2) 5 1 = q11EdgeS001G002082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge8 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (-257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-257137981495224755121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH6)) = q11EdgeS001G002082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P07AtanDown ^ 2) 5 0 q11EdgeS001G002082P07AtanH6 q11EdgeS001G002082P07AtanH5 q11EdgeS001G002082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c095f356c41581f8 : q11EdgeS001G002082P07AtanH4 = N3.frac (828822259151600534814407) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanH4_exact : hsum (-q11EdgeS001G002082P07AtanDown ^ 2) 4 2 = q11EdgeS001G002082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge8 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (-257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P07AtanH4 = N3.frac (828822259151600534814407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c095f356c41581f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-257137981495224755121 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-257137981495224755121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH5) = N3.frac (-257137981495224755121) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-257137981495224755121 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828822259151600534814407 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH5)) = N3.frac (828822259151600534814407) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828822259151600534814407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828822259151600534814407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH5)) = q11EdgeS001G002082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P07AtanDown ^ 2) 4 1 q11EdgeS001G002082P07AtanH5 q11EdgeS001G002082P07AtanH4 q11EdgeS001G002082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dedc2b50afcff53d : q11EdgeS001G002082P07AtanH3 = N3.frac (62633137170267136717300674276630384846140318375) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanH3_exact : hsum (-q11EdgeS001G002082P07AtanDown ^ 2) 3 3 = q11EdgeS001G002082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge8 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (-257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P07AtanH3 = N3.frac (62633137170267136717300674276630384846140318375) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dedc2b50afcff53d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P07AtanH4 = N3.frac (828822259151600534814407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c095f356c41581f8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-257137981495224755121 : Int) * (828822259151600534814407 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-23680186970728292751986911306771593528647583 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH4) = N3.frac (-23680186970728292751986911306771593528647583) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-23680186970728292751986911306771593528647583 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62633137170267136717300674276630384846140318375 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH4)) = N3.frac (62633137170267136717300674276630384846140318375) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62633137170267136717300674276630384846140318375 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62633137170267136717300674276630384846140318375 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH4)) = q11EdgeS001G002082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P07AtanDown ^ 2) 3 2 q11EdgeS001G002082P07AtanH4 q11EdgeS001G002082P07AtanH3 q11EdgeS001G002082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4569bbedb1a9e756 : q11EdgeS001G002082P07AtanH2 = N3.frac (4733446785942315443301578077589447550799164573182781807171189438398891) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanH2_exact : hsum (-q11EdgeS001G002082P07AtanDown ^ 2) 2 4 = q11EdgeS001G002082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge8 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (-257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P07AtanH2 = N3.frac (4733446785942315443301578077589447550799164573182781807171189438398891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4569bbedb1a9e756
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P07AtanH3 = N3.frac (62633137170267136717300674276630384846140318375) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dedc2b50afcff53d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-257137981495224755121 : Int) * (62633137170267136717300674276630384846140318375 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-2300765495239432111963315545201489552194569036871789900609193092625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH3) = N3.frac (-2300765495239432111963315545201489552194569036871789900609193092625) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-2300765495239432111963315545201489552194569036871789900609193092625 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4733446785942315443301578077589447550799164573182781807171189438398891 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH3)) = N3.frac (4733446785942315443301578077589447550799164573182781807171189438398891) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4733446785942315443301578077589447550799164573182781807171189438398891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4733446785942315443301578077589447550799164573182781807171189438398891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH3)) = q11EdgeS001G002082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P07AtanDown ^ 2) 2 3 q11EdgeS001G002082P07AtanH3 q11EdgeS001G002082P07AtanH2 q11EdgeS001G002082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_683c43b511dc41fc : q11EdgeS001G002082P07AtanH1 = N3.frac (1788940212318190957313225439505374864365257221777564490335407537699090521284526911512010778447) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanH1_exact : hsum (-q11EdgeS001G002082P07AtanDown ^ 2) 1 5 = q11EdgeS001G002082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge8 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (-257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P07AtanH1 = N3.frac (1788940212318190957313225439505374864365257221777564490335407537699090521284526911512010778447) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_683c43b511dc41fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P07AtanH2 = N3.frac (4733446785942315443301578077589447550799164573182781807171189438398891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4569bbedb1a9e756
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-257137981495224755121 : Int) * (4733446785942315443301578077589447550799164573182781807171189438398891 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-1217148952052266201002255431625972453344988216153136741465352577588340835736463309792970811 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH2) = N3.frac (-1217148952052266201002255431625972453344988216153136741465352577588340835736463309792970811) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-1217148952052266201002255431625972453344988216153136741465352577588340835736463309792970811 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1788940212318190957313225439505374864365257221777564490335407537699090521284526911512010778447 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH2)) = N3.frac (1788940212318190957313225439505374864365257221777564490335407537699090521284526911512010778447) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1788940212318190957313225439505374864365257221777564490335407537699090521284526911512010778447 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1788940212318190957313225439505374864365257221777564490335407537699090521284526911512010778447 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH2)) = q11EdgeS001G002082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P07AtanDown ^ 2) 1 4 q11EdgeS001G002082P07AtanH2 q11EdgeS001G002082P07AtanH1 q11EdgeS001G002082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eb15d1ce108582c2 : q11EdgeS001G002082P07AtanH0 = N3.frac (135291061475035642815240078398016536333746687757184257834106554620389914292457624658151904855520240892234874330120651) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanH0_exact : hsum (-q11EdgeS001G002082P07AtanDown ^ 2) 0 6 = q11EdgeS001G002082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge8 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (-257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P07AtanH0 = N3.frac (135291061475035642815240078398016536333746687757184257834106554620389914292457624658151904855520240892234874330120651) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_eb15d1ce108582c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P07AtanH1 = N3.frac (1788940212318190957313225439505374864365257221777564490335407537699090521284526911512010778447) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_683c43b511dc41fc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-257137981495224755121 : Int) * (1788940212318190957313225439505374864365257221777564490335407537699090521284526911512010778447 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-153334825070379476969121946227136121214915985040715086965703956704754297064036818584635395646656623037909386559029 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH1) = N3.frac (-153334825070379476969121946227136121214915985040715086965703956704754297064036818584635395646656623037909386559029) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-153334825070379476969121946227136121214915985040715086965703956704754297064036818584635395646656623037909386559029 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135291061475035642815240078398016536333746687757184257834106554620389914292457624658151904855520240892234874330120651 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH1)) = N3.frac (135291061475035642815240078398016536333746687757184257834106554620389914292457624658151904855520240892234874330120651) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135291061475035642815240078398016536333746687757184257834106554620389914292457624658151904855520240892234874330120651 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135291061475035642815240078398016536333746687757184257834106554620389914292457624658151904855520240892234874330120651 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P07AtanDown ^ 2)) * q11EdgeS001G002082P07AtanH1)) = q11EdgeS001G002082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P07AtanDown ^ 2) 0 5 q11EdgeS001G002082P07AtanH1 q11EdgeS001G002082P07AtanH0 q11EdgeS001G002082P07AtanH1_exact hBridge33
theorem q11EdgeS001G002082P07AtanP0_exact : (q11EdgeS001G002082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G002082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0591f6100874c1d0 : q11EdgeS001G002082P07AtanP1 = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanP1_exact : (q11EdgeS001G002082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G002082P07AtanP1 = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0591f6100874c1d0
  have hBridge2 : q11EdgeS001G002082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge10 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (257137981495224755121 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P07AtanP0 * (q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (257137981495224755121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (257137981495224755121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P07AtanP0 * (q11EdgeS001G002082P07AtanDown ^ 2)) = q11EdgeS001G002082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P07AtanDown ^ 2) 0 q11EdgeS001G002082P07AtanP0 q11EdgeS001G002082P07AtanP1 q11EdgeS001G002082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_778b748c9fb3abbc : q11EdgeS001G002082P07AtanP2 = N3.frac (66119941527438548591314259486654415724641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanP2_exact : (q11EdgeS001G002082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G002082P07AtanP2 = N3.frac (66119941527438548591314259486654415724641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_778b748c9fb3abbc
  have hBridge2 : q11EdgeS001G002082P07AtanP1 = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0591f6100874c1d0
  have hBridge3 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge10 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (257137981495224755121 : Int) * (257137981495224755121 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (66119941527438548591314259486654415724641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P07AtanP1 * (q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (66119941527438548591314259486654415724641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66119941527438548591314259486654415724641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (66119941527438548591314259486654415724641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P07AtanP1 * (q11EdgeS001G002082P07AtanDown ^ 2)) = q11EdgeS001G002082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P07AtanDown ^ 2) 1 q11EdgeS001G002082P07AtanP1 q11EdgeS001G002082P07AtanP2 q11EdgeS001G002082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4b0ea465dc388662 : q11EdgeS001G002082P07AtanP3 = N3.frac (17001948300947836337881536749417676566002722884609670990636561) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanP3_exact : (q11EdgeS001G002082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G002082P07AtanP3 = N3.frac (17001948300947836337881536749417676566002722884609670990636561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4b0ea465dc388662
  have hBridge2 : q11EdgeS001G002082P07AtanP2 = N3.frac (66119941527438548591314259486654415724641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_778b748c9fb3abbc
  have hBridge3 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge10 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66119941527438548591314259486654415724641 : Int) * (257137981495224755121 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (17001948300947836337881536749417676566002722884609670990636561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P07AtanP2 * (q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (17001948300947836337881536749417676566002722884609670990636561) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17001948300947836337881536749417676566002722884609670990636561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (17001948300947836337881536749417676566002722884609670990636561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P07AtanP2 * (q11EdgeS001G002082P07AtanDown ^ 2)) = q11EdgeS001G002082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P07AtanDown ^ 2) 2 q11EdgeS001G002082P07AtanP2 q11EdgeS001G002082P07AtanP3 q11EdgeS001G002082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1937d1687b667ed0 : q11EdgeS001G002082P07AtanP4 = N3.frac (4371846667591892706158086439544733730530484619798505405956602256329709405134578881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanP4_exact : (q11EdgeS001G002082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G002082P07AtanP4 = N3.frac (4371846667591892706158086439544733730530484619798505405956602256329709405134578881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1937d1687b667ed0
  have hBridge2 : q11EdgeS001G002082P07AtanP3 = N3.frac (17001948300947836337881536749417676566002722884609670990636561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4b0ea465dc388662
  have hBridge3 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge10 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17001948300947836337881536749417676566002722884609670990636561 : Int) * (257137981495224755121 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4371846667591892706158086439544733730530484619798505405956602256329709405134578881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P07AtanP3 * (q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (4371846667591892706158086439544733730530484619798505405956602256329709405134578881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4371846667591892706158086439544733730530484619798505405956602256329709405134578881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4371846667591892706158086439544733730530484619798505405956602256329709405134578881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P07AtanP3 * (q11EdgeS001G002082P07AtanDown ^ 2)) = q11EdgeS001G002082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P07AtanDown ^ 2) 3 q11EdgeS001G002082P07AtanP3 q11EdgeS001G002082P07AtanP4 q11EdgeS001G002082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e882ed8dd73fc8aa : q11EdgeS001G002082P07AtanP5 = N3.frac (1124167827511204117814871566060055756388698406513648354170437705839318993897093059140441667392683199601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanP5_exact : (q11EdgeS001G002082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G002082P07AtanP5 = N3.frac (1124167827511204117814871566060055756388698406513648354170437705839318993897093059140441667392683199601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e882ed8dd73fc8aa
  have hBridge2 : q11EdgeS001G002082P07AtanP4 = N3.frac (4371846667591892706158086439544733730530484619798505405956602256329709405134578881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1937d1687b667ed0
  have hBridge3 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge10 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4371846667591892706158086439544733730530484619798505405956602256329709405134578881 : Int) * (257137981495224755121 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1124167827511204117814871566060055756388698406513648354170437705839318993897093059140441667392683199601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P07AtanP4 * (q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (1124167827511204117814871566060055756388698406513648354170437705839318993897093059140441667392683199601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1124167827511204117814871566060055756388698406513648354170437705839318993897093059140441667392683199601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1124167827511204117814871566060055756388698406513648354170437705839318993897093059140441667392683199601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P07AtanP4 * (q11EdgeS001G002082P07AtanDown ^ 2)) = q11EdgeS001G002082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P07AtanDown ^ 2) 4 q11EdgeS001G002082P07AtanP4 q11EdgeS001G002082P07AtanP5 q11EdgeS001G002082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3f13d5637d59116c : q11EdgeS001G002082P07AtanP6 = N3.frac (289066246028103018827944832399707466859374646206036386393003699104154088477311611522578769488202087600347613650535989906721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanP6_exact : (q11EdgeS001G002082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G002082P07AtanP6 = N3.frac (289066246028103018827944832399707466859374646206036386393003699104154088477311611522578769488202087600347613650535989906721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3f13d5637d59116c
  have hBridge2 : q11EdgeS001G002082P07AtanP5 = N3.frac (1124167827511204117814871566060055756388698406513648354170437705839318993897093059140441667392683199601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e882ed8dd73fc8aa
  have hBridge3 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16035522489 : Int) * (16035522489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (257137981495224755121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P07AtanDown ^ 2) = (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanDown) := pow_two q11EdgeS001G002082P07AtanDown
  have hBridge10 : (q11EdgeS001G002082P07AtanDown ^ 2) = N3.frac (257137981495224755121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1124167827511204117814871566060055756388698406513648354170437705839318993897093059140441667392683199601 : Int) * (257137981495224755121 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (289066246028103018827944832399707466859374646206036386393003699104154088477311611522578769488202087600347613650535989906721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P07AtanP5 * (q11EdgeS001G002082P07AtanDown ^ 2)) = N3.frac (289066246028103018827944832399707466859374646206036386393003699104154088477311611522578769488202087600347613650535989906721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (289066246028103018827944832399707466859374646206036386393003699104154088477311611522578769488202087600347613650535989906721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (289066246028103018827944832399707466859374646206036386393003699104154088477311611522578769488202087600347613650535989906721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P07AtanP5 * (q11EdgeS001G002082P07AtanDown ^ 2)) = q11EdgeS001G002082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P07AtanDown ^ 2) 5 q11EdgeS001G002082P07AtanP5 q11EdgeS001G002082P07AtanP6 q11EdgeS001G002082P07AtanP5_exact hBridge19
def q11EdgeS001G002082P07AtanSeries : QI := ⟨((2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057 : Rat) / (715 * 2 ^ 494)), ((2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS001G002082P07AtanShifted : QI := ⟨((2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057 : Rat) / (715 * 2 ^ 494)), ((2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS001G002082P07AtanPositive : QI := ⟨((1055010255190808337239227427785954105305562100539908418160349641266768562896773754879125940902590693537082160789847637914012893192012450136515079990011410190164329501 : Rat) / (13637542724609375 * 2 ^ 494)), ((1055010255191442733794035630800123853495339457285937188663929363331622574147136805330834512597342838953735170591614097257932558935750325217639056777407227315057294307 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS001G002082P07AtanValue : QI := ⟨((103939959415 : Rat) / 68719476736), ((831519675321 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f81cb75d95a71772 : q11EdgeS001G002082P07AtanSeries.lo = N3.frac (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd9cbacb5056bad3 : q11EdgeS001G002082P07AtanSeries.hi = N3.frac (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanSeries_exact : atser q11EdgeS001G002082P07AtanRatio = q11EdgeS001G002082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082P07AtanRatio q11EdgeS001G002082P07AtanDown q11EdgeS001G002082P07AtanUp q11EdgeS001G002082P07AtanH0 q11EdgeS001G002082P07AtanP6 q11EdgeS001G002082P07AtanSeries
    q11EdgeS001G002082P07AtanDown_exact q11EdgeS001G002082P07AtanUp_exact q11EdgeS001G002082P07AtanH0_exact q11EdgeS001G002082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P07AtanDown = N3.frac (16035522489) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G002082P07AtanUp = N3.frac (64142089957) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082P07AtanH0 = N3.frac (135291061475035642815240078398016536333746687757184257834106554620389914292457624658151904855520240892234874330120651) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_eb15d1ce108582c2
  have hBridge7 : q11EdgeS001G002082P07AtanP6 = N3.frac (289066246028103018827944832399707466859374646206036386393003699104154088477311611522578769488202087600347613650535989906721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3f13d5637d59116c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16035522489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16035522489 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (16035522489 : Int) * (135291061475035642815240078398016536333746687757184257834106554620389914292457624658151904855520240892234874330120651 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (2169462858843615562440353549085517261373680621159589137815590087837569328585486763285315807488883118622129752790738509193820339 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanH0) = N3.frac (2169462858843615562440353549085517261373680621159589137815590087837569328585486763285315807488883118622129752790738509193820339) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16035522489 : Int) * (289066246028103018827944832399707466859374646206036386393003699104154088477311611522578769488202087600347613650535989906721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4635328288994452884424299781596844921844724339713315001557304409244852039099226112831143389402011595892122202910653253053101607748569 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanP6) = N3.frac (4635328288994452884424299781596844921844724339713315001557304409244852039099226112831143389402011595892122202910653253053101607748569) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4635328288994452884424299781596844921844724339713315001557304409244852039099226112831143389402011595892122202910653253053101607748569 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4635328288994452884424299781596844921844724339713315001557304409244852039099226112831143389402011595892122202910653253053101607748569 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanP6) / (13 : Rat)) = N3.frac (4635328288994452884424299781596844921844724339713315001557304409244852039099226112831143389402011595892122202910653253053101607748569) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((2169462858843615562440353549085517261373680621159589137815590087837569328585486763285315807488883118622129752790738509193820339 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4635328288994452884424299781596844921844724339713315001557304409244852039099226112831143389402011595892122202910653253053101607748569 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanH0) - ((q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanP6) / (13 : Rat))) = N3.frac (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((2169462858843615562440353549085517261373680621159589137815590087837569328585486763285315807488883118622129752790738509193820339 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4635328288994452884424299781596844921844724339713315001557304409244852039099226112831143389402011595892122202910653253053101607748569 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2130959727610199538818326826339288043056376007734933638082719982761925764453909935259604516001630650072099179084104969957769750439095617378183948063647 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanH0) + ((q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanP6) / (13 : Rat))) = N3.frac (2130959727610199538818326826339288043056376007734933638082719982761925764453909935259604516001630650072099179084104969957769750439095617378183948063647) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64142089957 : Int) * 274877906944 - (16035522489 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G002082P07AtanUp - q11EdgeS001G002082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((2130959727610199538818326826339288043056376007734933638082719982761925764453909935259604516001630650072099179084104969957769750439095617378183948063647 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanH0) + ((q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P07AtanUp - q11EdgeS001G002082P07AtanDown)) = N3.frac (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082P07AtanSeries.lo = N3.frac (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f81cb75d95a71772
  have hBridge52 : q11EdgeS001G002082P07AtanSeries.hi = N3.frac (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd9cbacb5056bad3
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanH0) - ((q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanP6) / (13 : Rat))) = q11EdgeS001G002082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanH0) + ((q11EdgeS001G002082P07AtanDown * q11EdgeS001G002082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P07AtanUp - q11EdgeS001G002082P07AtanDown)) = q11EdgeS001G002082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_03b81f3e4d255536 : q11EdgeS001G002082P07AtanShifted.lo = N3.frac (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_733593150087fd96 : q11EdgeS001G002082P07AtanShifted.hi = N3.frac (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanShifted_exact : atanS q11EdgeS001G002082P07AtanReduced = q11EdgeS001G002082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082P07AtanReduced q11EdgeS001G002082P07AtanRatio q11EdgeS001G002082P07AtanIndex q11EdgeS001G002082P07AtanSeries q11EdgeS001G002082P07AtanShifted
    q11EdgeS001G002082P07AtanIndex_exact q11EdgeS001G002082P07AtanRatio_exact q11EdgeS001G002082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P07AtanSeries.lo = N3.frac (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f81cb75d95a71772
  have hBridge5 : q11EdgeS001G002082P07AtanSeries.hi = N3.frac (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd9cbacb5056bad3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082P07AtanSeries.lo) = N3.frac (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082P07AtanSeries.hi) = N3.frac (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082P07AtanShifted.lo = N3.frac (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03b81f3e4d255536
  have hBridge17 : q11EdgeS001G002082P07AtanShifted.hi = N3.frac (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_733593150087fd96
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082P07AtanSeries.lo) = q11EdgeS001G002082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082P07AtanSeries.hi) = q11EdgeS001G002082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fa758dc33c0b5162 : q11EdgeS001G002082P07AtanPositive.lo = N3.frac (1055010255190808337239227427785954105305562100539908418160349641266768562896773754879125940902590693537082160789847637914012893192012450136515079990011410190164329501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6f8a2639dd7ad73 : q11EdgeS001G002082P07AtanPositive.hi = N3.frac (1055010255191442733794035630800123853495339457285937188663929363331622574147136805330834512597342838953735170591614097257932558935750325217639056777407227315057294307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P07AtanPositive_exact : atanP q11EdgeS001G002082P07AtanMagnitude = q11EdgeS001G002082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082P07AtanMagnitude q11EdgeS001G002082P07AtanReduced q11EdgeS001G002082P07AtanShifted q11EdgeS001G002082P07AtanPositive
    q11EdgeS001G002082P07AtanReduced_exact q11EdgeS001G002082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P07AtanMagnitude = N3.frac (200006882786032980323) (11667779715625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11667779715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11667779715624999999 rfl
  have hInt7 : (1 : Int) * 11667779715625000000 < (200006882786032980323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188339103070407980322 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082P07AtanShifted.lo = N3.frac (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03b81f3e4d255536
  have hBridge24 : q11EdgeS001G002082P07AtanShifted.hi = N3.frac (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_733593150087fd96
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (2130959727643459678842093797650825100505331095226956266747771657200406755968415989083673604973037152552760999844165462946472490741334160748709354722207 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1055010255190808337239227427785954105305562100539908418160349641266768562896773754879125940902590693537082160789847637914012893192012450136515079990011410190164329501 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P07AtanShifted.hi) = N3.frac (1055010255190808337239227427785954105305562100539908418160349641266768562896773754879125940902590693537082160789847637914012893192012450136515079990011410190164329501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (2130959727610199028932215036949470756383400032081992235163042614297275593150424918325880215086758238646326344862829421824327430267237781537007095721057 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1055010255191442733794035630800123853495339457285937188663929363331622574147136805330834512597342838953735170591614097257932558935750325217639056777407227315057294307 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P07AtanShifted.lo) = N3.frac (1055010255191442733794035630800123853495339457285937188663929363331622574147136805330834512597342838953735170591614097257932558935750325217639056777407227315057294307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082P07AtanPositive.lo = N3.frac (1055010255190808337239227427785954105305562100539908418160349641266768562896773754879125940902590693537082160789847637914012893192012450136515079990011410190164329501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa758dc33c0b5162
  have hBridge46 : q11EdgeS001G002082P07AtanPositive.hi = N3.frac (1055010255191442733794035630800123853495339457285937188663929363331622574147136805330834512597342838953735170591614097257932558935750325217639056777407227315057294307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b6f8a2639dd7ad73
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1055010255190808337239227427785954105305562100539908418160349641266768562896773754879125940902590693537082160789847637914012893192012450136515079990011410190164329501 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1055010255190808337239227427785954105305562100539908418160349641266768562896773754879125940902590693537082160789847637914012893192012450136515079990011410190164329501 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P07AtanShifted.hi) = q11EdgeS001G002082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1055010255191442733794035630800123853495339457285937188663929363331622574147136805330834512597342838953735170591614097257932558935750325217639056777407227315057294307 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1055010255191442733794035630800123853495339457285937188663929363331622574147136805330834512597342838953735170591614097257932558935750325217639056777407227315057294307 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P07AtanShifted.lo) = q11EdgeS001G002082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082P07AtanValue_exact : atanI q11EdgeS001G002082P07AtanArgument = q11EdgeS001G002082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082P07AtanArgument q11EdgeS001G002082P07AtanMagnitude q11EdgeS001G002082P07AtanPositive q11EdgeS001G002082P07AtanValue
    q11EdgeS001G002082P07AtanMagnitude_exact q11EdgeS001G002082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P07AtanArgument = N3.frac (200006882786032980323) (11667779715625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11667779715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11667779715624999999 rfl
  have hInt7 : (0 : Int) * 11667779715625000000 ≤ (200006882786032980323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200006882786032980323 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P07AtanPositive.lo = N3.frac (1055010255190808337239227427785954105305562100539908418160349641266768562896773754879125940902590693537082160789847637914012893192012450136515079990011410190164329501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa758dc33c0b5162
  have hBridge10 : q11EdgeS001G002082P07AtanPositive.hi = N3.frac (1055010255191442733794035630800123853495339457285937188663929363331622574147136805330834512597342838953735170591614097257932558935750325217639056777407227315057294307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b6f8a2639dd7ad73
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1663039350640 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1055010255190808337239227427785954105305562100539908418160349641266768562896773754879125940902590693537082160789847637914012893192012450136515079990011410190164329501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 565266661085750088383058610467492624562677430704658517163407855554402751400382928893790630778496552917495981127335554052692705673577303678076271000815634576127819776 rfl
  have hInt13 : (1055010255190808337239227427785954105305562100539908418160349641266768562896773754879125940902590693537082160789847637914012893192012450136515079990011410190164329501 : Int) * 1099511627776 < ((1663039350640 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 132249030625479425816267020564417971878024966797045974356685027611891246492158451851840264124752434388527848795103738250508951392263672570047940199184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS001G002082P07AtanPositive.lo) = N3.frac (1663039350640) 1099511627776 := root129_rdn_cert (1663039350640 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1663039350642 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1055010255191442733794035630800123853495339457285937188663929363331622574147136805330834512597342838953735170591614097257932558935750325217639056777407227315057294307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 565277358007174269770982404753712906974723113321829468156612722077803426630745292617090139807656110521394944638132951824547757717708096601966026805495658191867871231 rfl
  have hInt17 : (1055010255191442733794035630800123853495339457285937188663929363331622574147136805330834512597342838953735170591614097257932558935750325217639056777407227315057294307 : Int) * 1099511627776 ≤ (1663039350642 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 132238333704055244428343226278197689465979284179875023363480161088490571261796088128540755095592876784628885284306340478653899348132879646158184394504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS001G002082P07AtanPositive.hi) = N3.frac (1663039350642) 1099511627776 := root129_rup_cert (1663039350642 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082P07AtanValue.lo = N3.frac (103939959415) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G002082P07AtanValue.hi = N3.frac (831519675321) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663039350640 : Int) * 68719476736 = (103939959415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082P07AtanPositive.lo) = q11EdgeS001G002082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663039350642 : Int) * 549755813888 = (831519675321 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082P07AtanPositive.hi) = q11EdgeS001G002082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082P07 : EV := ⟨⟨((-466932375887 : Rat) / 549755813888), ((-933864751771 : Rat) / 1099511627776)⟩, ⟨((544325194479 : Rat) / 2199023255552), ((272162597241 : Rat) / 1099511627776)⟩, ⟨((103939959415 : Rat) / 68719476736), ((831519675321 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G002082P07AtU_exact : edge q11EdgeS001G002082P07U q11EdgeS001G002082Y = q11EdgeS001G002082P07 := by
  refine q11Edge082_exact q11EdgeS001G002082P07U q11EdgeS001G002082Y q11EdgeS001G002082P07LogArgument q11EdgeS001G002082P07AtanArgument q11EdgeS001G002082P07LogValue q11EdgeS001G002082P07AtanValue q11EdgeS001G002082P07
    q11EdgeS001G002082P07LogArgument_exact q11EdgeS001G002082P07AtanArgument_exact q11EdgeS001G002082P07LogValue_exact q11EdgeS001G002082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P07U = N3.frac (200006882786032980323) (156416144302044400625) := rfl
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
  have hInt17 : 0 < (156416144302044400625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156416144302044400624 rfl
  have hInt18 : (0 : Int) * 156416144302044400625 ≤ (200006882786032980323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200006882786032980323 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082P07LogValue.lo = N3.frac (544325194479) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G002082P07LogValue.hi = N3.frac (272162597241) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544325194479 : Int) * (2199023255552 : Int) = (544325194479 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.lo) = N3.frac (544325194479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272162597241 : Int) * (1099511627776 : Int) = (272162597241 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.hi) = N3.frac (272162597241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082P07AtanValue.lo = N3.frac (103939959415) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G002082P07AtanValue.hi = N3.frac (831519675321) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544325194479 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654698061073 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654698061073) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156416144302044400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343962738863973092671640043520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200006882786032980323 : Int) * (-1654698061073 : Int) * (343962738863973092671640043520000 : Int) = (-330951001147303552865899661266579 : Int) * 156416144302044400625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.lo) - (1 : Rat))) = N3.frac (-330951001147303552865899661266579) (343962738863973092671640043520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268720889737478978649718784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (103939959415 : Int) * (268720889737478978649718784 : Int) = (30318713752630568533984375 : Int) * 250265830883271041 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082P07AtanValue.lo) = N3.frac (30318713752630568533984375) (268720889737478978649718784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343962738863973092671640043520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268720889737478978649718784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343962738863973092671640043520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-330951001147303552865899661266579 : Int) * 268720889737478978649718784 + (30318713752630568533984375 : Int) * 343962738863973092671640043520000) * (343962738863973092671640043520000 : Int) = (-292143047543936425142399661266579 : Int) * 343962738863973092671640043520000 * 268720889737478978649718784 := rfl
  have hBridge57 : ((q11EdgeS001G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P07AtanValue.lo)) = N3.frac (-292143047543936425142399661266579) (343962738863973092671640043520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272162597241 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827349030535 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827349030535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156416144302044400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34396273886397309267164004352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (200006882786032980323 : Int) * (-827349030535 : Int) * (34396273886397309267164004352000 : Int) = (-33095100114670353221754156232561 : Int) * 156416144302044400625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.hi) - (1 : Rat))) = N3.frac (-33095100114670353221754156232561) (34396273886397309267164004352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149767117899831829197750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (831519675321 : Int) * (2149767117899831829197750272 : Int) = (242549710021336242764765625 : Int) * 250265830883271041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082P07AtanValue.hi) = N3.frac (242549710021336242764765625) (2149767117899831829197750272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34396273886397309267164004352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149767117899831829197750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34396273886397309267164004352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-33095100114670353221754156232561 : Int) * 2149767117899831829197750272 + (242549710021336242764765625 : Int) * 34396273886397309267164004352000) * (34396273886397309267164004352000 : Int) = (-29214304754328973337517906232561 : Int) * 34396273886397309267164004352000 * 2149767117899831829197750272 := rfl
  have hBridge77 : ((q11EdgeS001G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P07AtanValue.hi)) = N3.frac (-29214304754328973337517906232561) (34396273886397309267164004352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343962738863973092671640043520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-933864751774 : Int) * 343962738863973092671640043520000 ≤ (-292143047543936425142399661266579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234517252238003577316063047581696 rfl
  have hInt80 : (-292143047543936425142399661266579 : Int) * 1099511627776 < ((-933864751774 : Int)+1) * 343962738863973092671640043520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109445486625969515355576995938303 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P07AtanValue.lo))) = N3.frac (-933864751774) 1099511627776 := root129_rdn_cert (-933864751774 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34396273886397309267164004352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-933864751771 : Int)-1) * 34396273886397309267164004352000 < (-29214304754328973337517906232561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25763689215611621283526988529663 rfl
  have hInt84 : (-29214304754328973337517906232561 : Int) * 1099511627776 ≤ (-933864751771 : Int) * 34396273886397309267164004352000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8632584670785687983637015822336 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P07AtanValue.hi))) = N3.frac (-933864751771) 1099511627776 := root129_rup_cert (-933864751771 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082P07.g.lo = N3.frac (-466932375887) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-933864751774 : Int) * 549755813888 = (-466932375887 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P07AtanValue.lo))) = q11EdgeS001G002082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082P07.g.hi = N3.frac (-933864751771) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-933864751771 : Int) * 1099511627776 = (-933864751771 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P07AtanValue.hi))) = q11EdgeS001G002082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082P07.l.lo = N3.frac (544325194479) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544325194479 : Int) * 2199023255552 = (544325194479 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.lo) = q11EdgeS001G002082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082P07.l.hi = N3.frac (272162597241) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272162597241 : Int) * 1099511627776 = (272162597241 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P07LogValue.hi) = q11EdgeS001G002082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082P07.a.lo = N3.frac (103939959415) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (103939959415 : Int) * 68719476736 = (103939959415 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G002082P07AtanValue.lo = q11EdgeS001G002082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082P07.a.hi = N3.frac (831519675321) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (831519675321 : Int) * 549755813888 = (831519675321 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G002082P07AtanValue.hi = q11EdgeS001G002082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082P07_exact : edge (q11EdgeS001G002082X - pinnedEdge 7) q11EdgeS001G002082Y = q11EdgeS001G002082P07 := by
  rw [q11EdgeS001G002082P07U_exact]
  exact q11EdgeS001G002082P07AtU_exact

end Li2Lean.P0.Q11Data
end
