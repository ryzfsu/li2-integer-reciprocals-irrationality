/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G025.Coordinates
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
def q11EdgeS003G025082F04U : Rat := ((35073263081577492098461 : Rat) / 5124434015719686445000)
def q11EdgeS003G025082F04LogArgument : Rat := ((1233396505298724715585498813560466889318568521 : Rat) / 26259823981464991623302801929116738025000000)
def q11EdgeS003G025082F04AtanArgument : Rat := ((35073263081577492098461 : Rat) / 1806300669650000000000)
theorem q11EdgeS003G025082F04U_exact : q11EdgeS003G025082X + frequencyEdge 4 = q11EdgeS003G025082F04U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 2 + (9 : Int) * 5124434015719686445000) * (5124434015719686445000 : Int) = (35073263081577492098461 : Int) * 5124434015719686445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G025082X + frequencyEdge 4) = N3.frac (35073263081577492098461) (5124434015719686445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082F04U = N3.frac (35073263081577492098461) (5124434015719686445000) := rfl
  have hInt9 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35073263081577492098461 : Int) * 5124434015719686445000 = (35073263081577492098461 : Int) * 5124434015719686445000 := rfl
  have hBridge12 : (q11EdgeS003G025082X + frequencyEdge 4) = q11EdgeS003G025082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082F04LogArgument_exact : q11EdgeS003G025082F04U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082F04LogArgument := by
  have hBridge1 : q11EdgeS003G025082F04U = N3.frac (35073263081577492098461) (5124434015719686445000) := rfl
  have hInt2 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35073263081577492098461 : Int) * (35073263081577492098461 : Int) * (26259823981464991623302801929116738025000000 : Int) = (1230133783189546677154376313560466889318568521 : Int) * 5124434015719686445000 * 5124434015719686445000 := rfl
  have hBridge6 : (q11EdgeS003G025082F04U * q11EdgeS003G025082F04U) = N3.frac (1230133783189546677154376313560466889318568521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04U ^ 2) = (q11EdgeS003G025082F04U * q11EdgeS003G025082F04U) := pow_two q11EdgeS003G025082F04U
  have hBridge8 : (q11EdgeS003G025082F04U ^ 2) = N3.frac (1230133783189546677154376313560466889318568521) (26259823981464991623302801929116738025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt10 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361260133930000000 : Int) * (361260133930000000 : Int) * (1050392959258599664932112077164669521 : Int) = (130508884367121537244900000000000000 : Int) * 1024886803143937289 * 1024886803143937289 := rfl
  have hBridge14 : (q11EdgeS003G025082Y * q11EdgeS003G025082Y) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G025082Y ^ 2) = (q11EdgeS003G025082Y * q11EdgeS003G025082Y) := pow_two q11EdgeS003G025082Y
  have hBridge16 : (q11EdgeS003G025082Y ^ 2) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := hBridge15.trans hBridge14
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1230133783189546677154376313560466889318568521 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 26259823981464991623302801929116738025000000) * (26259823981464991623302801929116738025000000 : Int) = (1233396505298724715585498813560466889318568521 : Int) * 26259823981464991623302801929116738025000000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082F04U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (1233396505298724715585498813560466889318568521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082F04LogArgument = N3.frac (1233396505298724715585498813560466889318568521) (26259823981464991623302801929116738025000000) := rfl
  have hInt23 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1233396505298724715585498813560466889318568521 : Int) * 26259823981464991623302801929116738025000000 = (1233396505298724715585498813560466889318568521 : Int) * 26259823981464991623302801929116738025000000 := rfl
  have hBridge26 : ((q11EdgeS003G025082F04U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082F04AtanArgument_exact : q11EdgeS003G025082F04U / q11EdgeS003G025082Y = q11EdgeS003G025082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G025082F04U = N3.frac (35073263081577492098461) (5124434015719686445000) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35073263081577492098461 : Int) * 1024886803143937289 * (1806300669650000000000 : Int) = (35073263081577492098461 : Int) * 5124434015719686445000 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082F04U / q11EdgeS003G025082Y) = N3.frac (35073263081577492098461) (1806300669650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082F04AtanArgument = N3.frac (35073263081577492098461) (1806300669650000000000) := rfl
  have hInt10 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35073263081577492098461 : Int) * 1806300669650000000000 = (35073263081577492098461 : Int) * 1806300669650000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082F04U / q11EdgeS003G025082Y) = q11EdgeS003G025082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082F04LogK : Int := 6
def q11EdgeS003G025082F04LogDown : Rat := ((806920512033 : Rat) / 1099511627776)
def q11EdgeS003G025082F04LogUp : Rat := ((403460256017 : Rat) / 549755813888)
def q11EdgeS003G025082F04LogY : Rat := ((-292591115743 : Rat) / 1906432139809)
theorem q11EdgeS003G025082F04LogK_exact : logRed q11EdgeS003G025082F04LogArgument = q11EdgeS003G025082F04LogK := by
  have hBridge1 : q11EdgeS003G025082F04LogArgument = N3.frac (1233396505298724715585498813560466889318568521) (26259823981464991623302801929116738025000000) := rfl
  have hInt2 : (26259823981464991623302801929116738025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10031592722725458865776500999274771847173881 : Int) * 1233396505298724715585498813560466889318568521 + (-471173432675059179530111016396537185916683772 : Int) * 26259823981464991623302801929116738025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082F04LogArgument.num = (1233396505298724715585498813560466889318568521 : Int) ∧ q11EdgeS003G025082F04LogArgument.den = (26259823981464991623302801929116738025000000 : Nat) := N3.canonical hInt2 (10031592722725458865776500999274771847173881) (-471173432675059179530111016396537185916683772) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1233396505298724715585498813560466889318568521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1233396505298724715585498813560466889318568521 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1233396505298724715585498813560466889318568521 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26259823981464991623302801929116738025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26259823981464991623302801929116738025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26259823981464991623302801929116738025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (840314367406879731945689661731735616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1233396505298724715585498813560466889318568521 : Int) * 1 * (840314367406879731945689661731735616800000000 : Int) = (1233396505298724715585498813560466889318568521 : Int) * 26259823981464991623302801929116738025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082F04LogArgument / pow2z (5 : Int)) = N3.frac (1233396505298724715585498813560466889318568521) (840314367406879731945689661731735616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (840314367406879731945689661731735616800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840314367406879731945689661731735616799999999 rfl
  have hInt41 : (4 : Int) * 840314367406879731945689661731735616800000000 < (1233396505298724715585498813560466889318568521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338932046268655218973737793754458200755705562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G025082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G025082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1233396505298724715585498813560466889318568521 : Int) - (Nat.log2 26259823981464991623302801929116738025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G025082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G025082F04LogDown_exact : rdn (q11EdgeS003G025082F04LogArgument / pow2z q11EdgeS003G025082F04LogK) = q11EdgeS003G025082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G025082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G025082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F04LogArgument = N3.frac (1233396505298724715585498813560466889318568521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1680628734813759463891379323463471233600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1233396505298724715585498813560466889318568521 : Int) * 1 * (1680628734813759463891379323463471233600000000 : Int) = (1233396505298724715585498813560466889318568521 : Int) * 26259823981464991623302801929116738025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F04LogArgument / pow2z q11EdgeS003G025082F04LogK) = N3.frac (1233396505298724715585498813560466889318568521) (1680628734813759463891379323463471233600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1680628734813759463891379323463471233600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (806920512033 : Int) * 1680628734813759463891379323463471233600000000 ≤ (1233396505298724715585498813560466889318568521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 938861673403059015012352889132348038102839296 rfl
  have hInt18 : (1233396505298724715585498813560466889318568521 : Int) * 1099511627776 < ((806920512033 : Int)+1) * 1680628734813759463891379323463471233600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741767061410700448879026434331123195497160703 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082F04LogArgument / pow2z q11EdgeS003G025082F04LogK)) = N3.frac (806920512033) 1099511627776 := root129_rdn_cert (806920512033 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082F04LogDown = N3.frac (806920512033) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (806920512033 : Int) * 1099511627776 = (806920512033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082F04LogArgument / pow2z q11EdgeS003G025082F04LogK)) = q11EdgeS003G025082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082F04LogUp_exact : rup (q11EdgeS003G025082F04LogArgument / pow2z q11EdgeS003G025082F04LogK) = q11EdgeS003G025082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G025082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G025082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F04LogArgument = N3.frac (1233396505298724715585498813560466889318568521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1680628734813759463891379323463471233600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1233396505298724715585498813560466889318568521 : Int) * 1 * (1680628734813759463891379323463471233600000000 : Int) = (1233396505298724715585498813560466889318568521 : Int) * 26259823981464991623302801929116738025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F04LogArgument / pow2z q11EdgeS003G025082F04LogK) = N3.frac (1233396505298724715585498813560466889318568521) (1680628734813759463891379323463471233600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1680628734813759463891379323463471233600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((806920512034 : Int)-1) * 1680628734813759463891379323463471233600000000 < (1233396505298724715585498813560466889318568521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938861673403059015012352889132348038102839295 rfl
  have hInt18 : (1233396505298724715585498813560466889318568521 : Int) * 1099511627776 ≤ (806920512034 : Int) * 1680628734813759463891379323463471233600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741767061410700448879026434331123195497160704 rfl
  have hBridge19 : (rup (q11EdgeS003G025082F04LogArgument / pow2z q11EdgeS003G025082F04LogK)) = N3.frac (806920512034) 1099511627776 := root129_rup_cert (806920512034 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082F04LogUp = N3.frac (403460256017) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (806920512034 : Int) * 549755813888 = (403460256017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082F04LogArgument / pow2z q11EdgeS003G025082F04LogK)) = q11EdgeS003G025082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082F04LogY_exact : logCoordinate q11EdgeS003G025082F04LogDown = q11EdgeS003G025082F04LogY := by
  have hBridge1 : q11EdgeS003G025082F04LogDown = N3.frac (806920512033) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((806920512033 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-292591115743 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082F04LogDown - (1 : Rat)) = N3.frac (-292591115743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((806920512033 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1906432139809 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082F04LogDown + (1 : Rat)) = N3.frac (1906432139809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-292591115743 : Int) * 1099511627776 * (1906432139809 : Int) = (-292591115743 : Int) * 1099511627776 * (1906432139809 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082F04LogDown - (1 : Rat)) / (q11EdgeS003G025082F04LogDown + (1 : Rat))) = N3.frac (-292591115743) (1906432139809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082F04LogDown = ((q11EdgeS003G025082F04LogDown - (1 : Rat)) / (q11EdgeS003G025082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082F04LogDown = N3.frac (-292591115743) (1906432139809) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt23 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-292591115743 : Int) * 1906432139809 = (-292591115743 : Int) * 1906432139809 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082F04LogDown = q11EdgeS003G025082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082F04LogH0 : Rat := ((2214940034308932894823587074068657457973241607282829860162412203200419656110992977136939130600571615978800127105468737360445548 : Rat) / 2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465)
def q11EdgeS003G025082F04LogH1 : Rat := ((204433176150365379009907195145206752097894138607954508275247613848972504395215471882512144942044311267 : Rat) / 604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265)
def q11EdgeS003G025082F04LogH2 : Rat := ((33840881338006513152254380105909429280290123423889178554555716854241436929888 : Rat) / 166353271062956685371622011742124249543203383479242090692589316875473174101065)
def q11EdgeS003G025082F04LogH3 : Rat := ((1332157573701425493618253229875742974570247458248815 : Rat) / 9154162944680017598531902389695023057857005726629173)
def q11EdgeS003G025082F04LogH4 : Rat := ((40749804589769550350099732 : Rat) / 359813866865975529733091619)
def q11EdgeS003G025082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082F04LogP1 : Rat := ((85609561011733622442049 : Rat) / 3634483503696722522556481)
def q11EdgeS003G025082F04LogP2 : Rat := ((7328996936621741532544803556590555938363318401 : Rat) / 13209470338643604038285573433903352175839835103361)
def q11EdgeS003G025082F04LogP3 : Rat := ((627432210400527798589881084272241796346413806350741099780544957843649 : Rat) / 48009602038371337769587882176659235077403573875683143057024333874595432641)
def q11EdgeS003G025082F04LogP4 : Rat := ((53714196097010871670396181631239335177726863638415972069306322349986247434322430536505196801 : Rat) / 174490106627505171150714823455031766125541123383681147293531821834271985576856341321187381553496321)
def q11EdgeS003G025082F04LogP5 : Rat := ((4598448747963276232710461374085159567028321218406120817399275870428751224819400431765084290483619637530128962685249 : Rat) / 634181414095949697845129298943218795371728861242257381594353257530073965316818836704005246390733968830976372959112748206401)
def q11EdgeS003G025082F04LogP6 : Rat := ((393671178648092183831790462127514171750787252196897808807172399418199701482865619297846234349458588183930200311418672075645794567929635201 : Rat) / 2304921887882789310523323416876408679880448030088374738056801416757851165826048149506025601251562267612364934614419856872673473316077702497968234881)
theorem q11EdgeS003G025082F04LogH6_exact : hsum (q11EdgeS003G025082F04LogY ^ 2) 6 0 = q11EdgeS003G025082F04LogH6 := by
  have hBridge1 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt2 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge6 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge8 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082F04LogH5_exact : hsum (q11EdgeS003G025082F04LogY ^ 2) 5 1 = q11EdgeS003G025082F04LogH5 := by
  have hBridge1 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt2 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge6 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge8 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85609561011733622442049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3634483503696722522556481 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH6)) = q11EdgeS003G025082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F04LogY ^ 2) 5 0 q11EdgeS003G025082F04LogH6 q11EdgeS003G025082F04LogH5 q11EdgeS003G025082F04LogH6_exact hBridge32
theorem q11EdgeS003G025082F04LogH4_exact : hsum (q11EdgeS003G025082F04LogY ^ 2) 4 2 = q11EdgeS003G025082F04LogH4 := by
  have hBridge1 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt2 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge6 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge8 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F04LogH4 = N3.frac (40749804589769550350099732) (359813866865975529733091619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39979318540663947748121291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85609561011733622442049 : Int) * (1 : Int) * (39979318540663947748121291 : Int) = (85609561011733622442049 : Int) * 3634483503696722522556481 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH5) = N3.frac (85609561011733622442049) (39979318540663947748121291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39979318540663947748121291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (359813866865975529733091619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39979318540663947748121291 + (85609561011733622442049 : Int) * 9) * (359813866865975529733091619 : Int) = (40749804589769550350099732 : Int) * 9 * 39979318540663947748121291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH5)) = N3.frac (40749804589769550350099732) (359813866865975529733091619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359813866865975529733091619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359813866865975529733091619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40749804589769550350099732 : Int) * 359813866865975529733091619 = (40749804589769550350099732 : Int) * 359813866865975529733091619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH5)) = q11EdgeS003G025082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F04LogY ^ 2) 4 1 q11EdgeS003G025082F04LogH5 q11EdgeS003G025082F04LogH4 q11EdgeS003G025082F04LogH5_exact hBridge32
theorem q11EdgeS003G025082F04LogH3_exact : hsum (q11EdgeS003G025082F04LogY ^ 2) 3 3 = q11EdgeS003G025082F04LogH3 := by
  have hBridge1 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt2 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge6 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge8 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F04LogH3 = N3.frac (1332157573701425493618253229875742974570247458248815) (9154162944680017598531902389695023057857005726629173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F04LogH4 = N3.frac (40749804589769550350099732) (359813866865975529733091619) := rfl
  have hInt19 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359813866865975529733091619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1307737563525716799790271769956431865408143675232739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85609561011733622442049 : Int) * (40749804589769550350099732 : Int) * (1307737563525716799790271769956431865408143675232739 : Int) = (3488572882244099118283065702758729880300540430868 : Int) * 3634483503696722522556481 * 359813866865975529733091619 := rfl
  have hBridge23 : ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH4) = N3.frac (3488572882244099118283065702758729880300540430868) (1307737563525716799790271769956431865408143675232739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1307737563525716799790271769956431865408143675232739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9154162944680017598531902389695023057857005726629173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1307737563525716799790271769956431865408143675232739 + (3488572882244099118283065702758729880300540430868 : Int) * 7) * (9154162944680017598531902389695023057857005726629173 : Int) = (1332157573701425493618253229875742974570247458248815 : Int) * 7 * 1307737563525716799790271769956431865408143675232739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH4)) = N3.frac (1332157573701425493618253229875742974570247458248815) (9154162944680017598531902389695023057857005726629173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9154162944680017598531902389695023057857005726629173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9154162944680017598531902389695023057857005726629173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1332157573701425493618253229875742974570247458248815 : Int) * 9154162944680017598531902389695023057857005726629173 = (1332157573701425493618253229875742974570247458248815 : Int) * 9154162944680017598531902389695023057857005726629173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH4)) = q11EdgeS003G025082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F04LogY ^ 2) 3 2 q11EdgeS003G025082F04LogH4 q11EdgeS003G025082F04LogH3 q11EdgeS003G025082F04LogH4_exact hBridge32
theorem q11EdgeS003G025082F04LogH2_exact : hsum (q11EdgeS003G025082F04LogY ^ 2) 2 4 = q11EdgeS003G025082F04LogH2 := by
  have hBridge1 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt2 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge6 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge8 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F04LogH2 = N3.frac (33840881338006513152254380105909429280290123423889178554555716854241436929888) (166353271062956685371622011742124249543203383479242090692589316875473174101065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F04LogH3 = N3.frac (1332157573701425493618253229875742974570247458248815) (9154162944680017598531902389695023057857005726629173) := rfl
  have hInt19 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9154162944680017598531902389695023057857005726629173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33270654212591337074324402348424849908640676695848418138517863375094634820213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85609561011733622442049 : Int) * (1332157573701425493618253229875742974570247458248815 : Int) * (33270654212591337074324402348424849908640676695848418138517863375094634820213 : Int) = (114045425083035215585995551496915874329889345608152083207570695829360421935 : Int) * 3634483503696722522556481 * 9154162944680017598531902389695023057857005726629173 := rfl
  have hBridge23 : ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH3) = N3.frac (114045425083035215585995551496915874329889345608152083207570695829360421935) (33270654212591337074324402348424849908640676695848418138517863375094634820213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33270654212591337074324402348424849908640676695848418138517863375094634820213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166353271062956685371622011742124249543203383479242090692589316875473174101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33270654212591337074324402348424849908640676695848418138517863375094634820213 + (114045425083035215585995551496915874329889345608152083207570695829360421935 : Int) * 5) * (166353271062956685371622011742124249543203383479242090692589316875473174101065 : Int) = (33840881338006513152254380105909429280290123423889178554555716854241436929888 : Int) * 5 * 33270654212591337074324402348424849908640676695848418138517863375094634820213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH3)) = N3.frac (33840881338006513152254380105909429280290123423889178554555716854241436929888) (166353271062956685371622011742124249543203383479242090692589316875473174101065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166353271062956685371622011742124249543203383479242090692589316875473174101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166353271062956685371622011742124249543203383479242090692589316875473174101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33840881338006513152254380105909429280290123423889178554555716854241436929888 : Int) * 166353271062956685371622011742124249543203383479242090692589316875473174101065 = (33840881338006513152254380105909429280290123423889178554555716854241436929888 : Int) * 166353271062956685371622011742124249543203383479242090692589316875473174101065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH3)) = q11EdgeS003G025082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F04LogY ^ 2) 2 3 q11EdgeS003G025082F04LogH3 q11EdgeS003G025082F04LogH2 q11EdgeS003G025082F04LogH3_exact hBridge32
theorem q11EdgeS003G025082F04LogH1_exact : hsum (q11EdgeS003G025082F04LogY ^ 2) 1 5 = q11EdgeS003G025082F04LogH1 := by
  have hBridge1 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt2 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge6 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge8 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F04LogH1 = N3.frac (204433176150365379009907195145206752097894138607954508275247613848972504395215471882512144942044311267) (604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F04LogH2 = N3.frac (33840881338006513152254380105909429280290123423889178554555716854241436929888) (166353271062956685371622011742124249543203383479242090692589316875473174101065) := rfl
  have hInt19 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166353271062956685371622011742124249543203383479242090692589316875473174101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85609561011733622442049 : Int) * (33840881338006513152254380105909429280290123423889178554555716854241436929888 : Int) * (604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 : Int) = (2897102995596906330831574054645062222894141099802783151218359630388361053946397656540719247756060512 : Int) * 3634483503696722522556481 * 166353271062956685371622011742124249543203383479242090692589316875473174101065 := rfl
  have hBridge23 : ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH2) = N3.frac (2897102995596906330831574054645062222894141099802783151218359630388361053946397656540719247756060512) (604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 + (2897102995596906330831574054645062222894141099802783151218359630388361053946397656540719247756060512 : Int) * 3) * (604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 : Int) = (204433176150365379009907195145206752097894138607954508275247613848972504395215471882512144942044311267 : Int) * 3 * 604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH2)) = N3.frac (204433176150365379009907195145206752097894138607954508275247613848972504395215471882512144942044311267) (604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (204433176150365379009907195145206752097894138607954508275247613848972504395215471882512144942044311267 : Int) * 604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 = (204433176150365379009907195145206752097894138607954508275247613848972504395215471882512144942044311267 : Int) * 604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH2)) = q11EdgeS003G025082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F04LogY ^ 2) 1 4 q11EdgeS003G025082F04LogH2 q11EdgeS003G025082F04LogH1 q11EdgeS003G025082F04LogH2_exact hBridge32
theorem q11EdgeS003G025082F04LogH0_exact : hsum (q11EdgeS003G025082F04LogY ^ 2) 0 6 = q11EdgeS003G025082F04LogH0 := by
  have hBridge1 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt2 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge6 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge8 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F04LogH0 = N3.frac (2214940034308932894823587074068657457973241607282829860162412203200419656110992977136939130600571615978800127105468737360445548) (2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F04LogH1 = N3.frac (204433176150365379009907195145206752097894138607954508275247613848972504395215471882512144942044311267) (604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265) := rfl
  have hInt19 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85609561011733622442049 : Int) * (204433176150365379009907195145206752097894138607954508275247613848972504395215471882512144942044311267 : Int) * (2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 : Int) = (17501434466467191790214053230404332010201103078408032937978165858713366288215707957560951856678413979466994802143064825266083 : Int) * 3634483503696722522556481 * 604608219464305418037226863271685069624999992524455175372087762655752430023807222677914277082864752265 := rfl
  have hBridge23 : ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH1) = N3.frac (17501434466467191790214053230404332010201103078408032937978165858713366288215707957560951856678413979466994802143064825266083) (2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 + (17501434466467191790214053230404332010201103078408032937978165858713366288215707957560951856678413979466994802143064825266083 : Int) * 1) * (2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 : Int) = (2214940034308932894823587074068657457973241607282829860162412203200419656110992977136939130600571615978800127105468737360445548 : Int) * 1 * 2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH1)) = N3.frac (2214940034308932894823587074068657457973241607282829860162412203200419656110992977136939130600571615978800127105468737360445548) (2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2214940034308932894823587074068657457973241607282829860162412203200419656110992977136939130600571615978800127105468737360445548 : Int) * 2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 = (2214940034308932894823587074068657457973241607282829860162412203200419656110992977136939130600571615978800127105468737360445548 : Int) * 2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082F04LogY ^ 2) * q11EdgeS003G025082F04LogH1)) = q11EdgeS003G025082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F04LogY ^ 2) 0 5 q11EdgeS003G025082F04LogH1 q11EdgeS003G025082F04LogH0 q11EdgeS003G025082F04LogH1_exact hBridge32
theorem q11EdgeS003G025082F04LogP0_exact : (q11EdgeS003G025082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082F04LogP0 := by
  have hBridge1 : q11EdgeS003G025082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082F04LogP1_exact : (q11EdgeS003G025082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082F04LogP1 := by
  have hBridge1 : q11EdgeS003G025082F04LogP1 = N3.frac (85609561011733622442049) (3634483503696722522556481) := rfl
  have hBridge2 : q11EdgeS003G025082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt4 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge8 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge10 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (85609561011733622442049 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1 * 3634483503696722522556481 := rfl
  have hBridge15 : (q11EdgeS003G025082F04LogP0 * (q11EdgeS003G025082F04LogY ^ 2)) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85609561011733622442049 : Int) * 3634483503696722522556481 = (85609561011733622442049 : Int) * 3634483503696722522556481 := rfl
  have hBridge19 : (q11EdgeS003G025082F04LogP0 * (q11EdgeS003G025082F04LogY ^ 2)) = q11EdgeS003G025082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F04LogY ^ 2) 0 q11EdgeS003G025082F04LogP0 q11EdgeS003G025082F04LogP1 q11EdgeS003G025082F04LogP0_exact hBridge19
theorem q11EdgeS003G025082F04LogP2_exact : (q11EdgeS003G025082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082F04LogP2 := by
  have hBridge1 : q11EdgeS003G025082F04LogP2 = N3.frac (7328996936621741532544803556590555938363318401) (13209470338643604038285573433903352175839835103361) := rfl
  have hBridge2 : q11EdgeS003G025082F04LogP1 = N3.frac (85609561011733622442049) (3634483503696722522556481) := rfl
  have hBridge3 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt4 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge8 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge10 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge9.trans hBridge8
  have hInt11 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13209470338643604038285573433903352175839835103361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85609561011733622442049 : Int) * (85609561011733622442049 : Int) * (13209470338643604038285573433903352175839835103361 : Int) = (7328996936621741532544803556590555938363318401 : Int) * 3634483503696722522556481 * 3634483503696722522556481 := rfl
  have hBridge15 : (q11EdgeS003G025082F04LogP1 * (q11EdgeS003G025082F04LogY ^ 2)) = N3.frac (7328996936621741532544803556590555938363318401) (13209470338643604038285573433903352175839835103361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13209470338643604038285573433903352175839835103361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13209470338643604038285573433903352175839835103361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7328996936621741532544803556590555938363318401 : Int) * 13209470338643604038285573433903352175839835103361 = (7328996936621741532544803556590555938363318401 : Int) * 13209470338643604038285573433903352175839835103361 := rfl
  have hBridge19 : (q11EdgeS003G025082F04LogP1 * (q11EdgeS003G025082F04LogY ^ 2)) = q11EdgeS003G025082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F04LogY ^ 2) 1 q11EdgeS003G025082F04LogP1 q11EdgeS003G025082F04LogP2 q11EdgeS003G025082F04LogP1_exact hBridge19
theorem q11EdgeS003G025082F04LogP3_exact : (q11EdgeS003G025082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082F04LogP3 := by
  have hBridge1 : q11EdgeS003G025082F04LogP3 = N3.frac (627432210400527798589881084272241796346413806350741099780544957843649) (48009602038371337769587882176659235077403573875683143057024333874595432641) := rfl
  have hBridge2 : q11EdgeS003G025082F04LogP2 = N3.frac (7328996936621741532544803556590555938363318401) (13209470338643604038285573433903352175839835103361) := rfl
  have hBridge3 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt4 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge8 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge10 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge9.trans hBridge8
  have hInt11 : (13209470338643604038285573433903352175839835103361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48009602038371337769587882176659235077403573875683143057024333874595432641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7328996936621741532544803556590555938363318401 : Int) * (85609561011733622442049 : Int) * (48009602038371337769587882176659235077403573875683143057024333874595432641 : Int) = (627432210400527798589881084272241796346413806350741099780544957843649 : Int) * 13209470338643604038285573433903352175839835103361 * 3634483503696722522556481 := rfl
  have hBridge15 : (q11EdgeS003G025082F04LogP2 * (q11EdgeS003G025082F04LogY ^ 2)) = N3.frac (627432210400527798589881084272241796346413806350741099780544957843649) (48009602038371337769587882176659235077403573875683143057024333874595432641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48009602038371337769587882176659235077403573875683143057024333874595432641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48009602038371337769587882176659235077403573875683143057024333874595432641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (627432210400527798589881084272241796346413806350741099780544957843649 : Int) * 48009602038371337769587882176659235077403573875683143057024333874595432641 = (627432210400527798589881084272241796346413806350741099780544957843649 : Int) * 48009602038371337769587882176659235077403573875683143057024333874595432641 := rfl
  have hBridge19 : (q11EdgeS003G025082F04LogP2 * (q11EdgeS003G025082F04LogY ^ 2)) = q11EdgeS003G025082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F04LogY ^ 2) 2 q11EdgeS003G025082F04LogP2 q11EdgeS003G025082F04LogP3 q11EdgeS003G025082F04LogP2_exact hBridge19
theorem q11EdgeS003G025082F04LogP4_exact : (q11EdgeS003G025082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082F04LogP4 := by
  have hBridge1 : q11EdgeS003G025082F04LogP4 = N3.frac (53714196097010871670396181631239335177726863638415972069306322349986247434322430536505196801) (174490106627505171150714823455031766125541123383681147293531821834271985576856341321187381553496321) := rfl
  have hBridge2 : q11EdgeS003G025082F04LogP3 = N3.frac (627432210400527798589881084272241796346413806350741099780544957843649) (48009602038371337769587882176659235077403573875683143057024333874595432641) := rfl
  have hBridge3 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt4 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge8 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge10 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge9.trans hBridge8
  have hInt11 : (48009602038371337769587882176659235077403573875683143057024333874595432641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (174490106627505171150714823455031766125541123383681147293531821834271985576856341321187381553496321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (627432210400527798589881084272241796346413806350741099780544957843649 : Int) * (85609561011733622442049 : Int) * (174490106627505171150714823455031766125541123383681147293531821834271985576856341321187381553496321 : Int) = (53714196097010871670396181631239335177726863638415972069306322349986247434322430536505196801 : Int) * 48009602038371337769587882176659235077403573875683143057024333874595432641 * 3634483503696722522556481 := rfl
  have hBridge15 : (q11EdgeS003G025082F04LogP3 * (q11EdgeS003G025082F04LogY ^ 2)) = N3.frac (53714196097010871670396181631239335177726863638415972069306322349986247434322430536505196801) (174490106627505171150714823455031766125541123383681147293531821834271985576856341321187381553496321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (174490106627505171150714823455031766125541123383681147293531821834271985576856341321187381553496321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (174490106627505171150714823455031766125541123383681147293531821834271985576856341321187381553496321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53714196097010871670396181631239335177726863638415972069306322349986247434322430536505196801 : Int) * 174490106627505171150714823455031766125541123383681147293531821834271985576856341321187381553496321 = (53714196097010871670396181631239335177726863638415972069306322349986247434322430536505196801 : Int) * 174490106627505171150714823455031766125541123383681147293531821834271985576856341321187381553496321 := rfl
  have hBridge19 : (q11EdgeS003G025082F04LogP3 * (q11EdgeS003G025082F04LogY ^ 2)) = q11EdgeS003G025082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F04LogY ^ 2) 3 q11EdgeS003G025082F04LogP3 q11EdgeS003G025082F04LogP4 q11EdgeS003G025082F04LogP3_exact hBridge19
theorem q11EdgeS003G025082F04LogP5_exact : (q11EdgeS003G025082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082F04LogP5 := by
  have hBridge1 : q11EdgeS003G025082F04LogP5 = N3.frac (4598448747963276232710461374085159567028321218406120817399275870428751224819400431765084290483619637530128962685249) (634181414095949697845129298943218795371728861242257381594353257530073965316818836704005246390733968830976372959112748206401) := rfl
  have hBridge2 : q11EdgeS003G025082F04LogP4 = N3.frac (53714196097010871670396181631239335177726863638415972069306322349986247434322430536505196801) (174490106627505171150714823455031766125541123383681147293531821834271985576856341321187381553496321) := rfl
  have hBridge3 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt4 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge8 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge10 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge9.trans hBridge8
  have hInt11 : (174490106627505171150714823455031766125541123383681147293531821834271985576856341321187381553496321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (634181414095949697845129298943218795371728861242257381594353257530073965316818836704005246390733968830976372959112748206401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53714196097010871670396181631239335177726863638415972069306322349986247434322430536505196801 : Int) * (85609561011733622442049 : Int) * (634181414095949697845129298943218795371728861242257381594353257530073965316818836704005246390733968830976372959112748206401 : Int) = (4598448747963276232710461374085159567028321218406120817399275870428751224819400431765084290483619637530128962685249 : Int) * 174490106627505171150714823455031766125541123383681147293531821834271985576856341321187381553496321 * 3634483503696722522556481 := rfl
  have hBridge15 : (q11EdgeS003G025082F04LogP4 * (q11EdgeS003G025082F04LogY ^ 2)) = N3.frac (4598448747963276232710461374085159567028321218406120817399275870428751224819400431765084290483619637530128962685249) (634181414095949697845129298943218795371728861242257381594353257530073965316818836704005246390733968830976372959112748206401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (634181414095949697845129298943218795371728861242257381594353257530073965316818836704005246390733968830976372959112748206401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (634181414095949697845129298943218795371728861242257381594353257530073965316818836704005246390733968830976372959112748206401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4598448747963276232710461374085159567028321218406120817399275870428751224819400431765084290483619637530128962685249 : Int) * 634181414095949697845129298943218795371728861242257381594353257530073965316818836704005246390733968830976372959112748206401 = (4598448747963276232710461374085159567028321218406120817399275870428751224819400431765084290483619637530128962685249 : Int) * 634181414095949697845129298943218795371728861242257381594353257530073965316818836704005246390733968830976372959112748206401 := rfl
  have hBridge19 : (q11EdgeS003G025082F04LogP4 * (q11EdgeS003G025082F04LogY ^ 2)) = q11EdgeS003G025082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F04LogY ^ 2) 4 q11EdgeS003G025082F04LogP4 q11EdgeS003G025082F04LogP5 q11EdgeS003G025082F04LogP4_exact hBridge19
theorem q11EdgeS003G025082F04LogP6_exact : (q11EdgeS003G025082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082F04LogP6 := by
  have hBridge1 : q11EdgeS003G025082F04LogP6 = N3.frac (393671178648092183831790462127514171750787252196897808807172399418199701482865619297846234349458588183930200311418672075645794567929635201) (2304921887882789310523323416876408679880448030088374738056801416757851165826048149506025601251562267612364934614419856872673473316077702497968234881) := rfl
  have hBridge2 : q11EdgeS003G025082F04LogP5 = N3.frac (4598448747963276232710461374085159567028321218406120817399275870428751224819400431765084290483619637530128962685249) (634181414095949697845129298943218795371728861242257381594353257530073965316818836704005246390733968830976372959112748206401) := rfl
  have hBridge3 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hInt4 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge8 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge10 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge9.trans hBridge8
  have hInt11 : (634181414095949697845129298943218795371728861242257381594353257530073965316818836704005246390733968830976372959112748206401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2304921887882789310523323416876408679880448030088374738056801416757851165826048149506025601251562267612364934614419856872673473316077702497968234881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4598448747963276232710461374085159567028321218406120817399275870428751224819400431765084290483619637530128962685249 : Int) * (85609561011733622442049 : Int) * (2304921887882789310523323416876408679880448030088374738056801416757851165826048149506025601251562267612364934614419856872673473316077702497968234881 : Int) = (393671178648092183831790462127514171750787252196897808807172399418199701482865619297846234349458588183930200311418672075645794567929635201 : Int) * 634181414095949697845129298943218795371728861242257381594353257530073965316818836704005246390733968830976372959112748206401 * 3634483503696722522556481 := rfl
  have hBridge15 : (q11EdgeS003G025082F04LogP5 * (q11EdgeS003G025082F04LogY ^ 2)) = N3.frac (393671178648092183831790462127514171750787252196897808807172399418199701482865619297846234349458588183930200311418672075645794567929635201) (2304921887882789310523323416876408679880448030088374738056801416757851165826048149506025601251562267612364934614419856872673473316077702497968234881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2304921887882789310523323416876408679880448030088374738056801416757851165826048149506025601251562267612364934614419856872673473316077702497968234881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2304921887882789310523323416876408679880448030088374738056801416757851165826048149506025601251562267612364934614419856872673473316077702497968234881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (393671178648092183831790462127514171750787252196897808807172399418199701482865619297846234349458588183930200311418672075645794567929635201 : Int) * 2304921887882789310523323416876408679880448030088374738056801416757851165826048149506025601251562267612364934614419856872673473316077702497968234881 = (393671178648092183831790462127514171750787252196897808807172399418199701482865619297846234349458588183930200311418672075645794567929635201 : Int) * 2304921887882789310523323416876408679880448030088374738056801416757851165826048149506025601251562267612364934614419856872673473316077702497968234881 := rfl
  have hBridge19 : (q11EdgeS003G025082F04LogP5 * (q11EdgeS003G025082F04LogY ^ 2)) = q11EdgeS003G025082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F04LogY ^ 2) 5 q11EdgeS003G025082F04LogP5 q11EdgeS003G025082F04LogP6 q11EdgeS003G025082F04LogP5_exact hBridge19
def q11EdgeS003G025082F04LogPositive : QI := ⟨((2116277783517 : Rat) / 549755813888), ((2116277783577 : Rat) / 549755813888)⟩
theorem q11EdgeS003G025082F04LogPositive_exact : logPos q11EdgeS003G025082F04LogArgument q11EdgeS003G025082F04LogK = q11EdgeS003G025082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082F04LogArgument q11EdgeS003G025082F04LogK q11EdgeS003G025082F04LogDown q11EdgeS003G025082F04LogUp q11EdgeS003G025082F04LogY q11EdgeS003G025082F04LogH0 q11EdgeS003G025082F04LogP6 q11EdgeS003G025082F04LogPositive
    q11EdgeS003G025082F04LogDown_exact q11EdgeS003G025082F04LogUp_exact q11EdgeS003G025082F04LogY_exact q11EdgeS003G025082F04LogH0_exact q11EdgeS003G025082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F04LogDown = N3.frac (806920512033) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082F04LogUp = N3.frac (403460256017) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G025082F04LogY = N3.frac (-292591115743) (1906432139809) := rfl
  have hBridge7 : q11EdgeS003G025082F04LogH0 = N3.frac (2214940034308932894823587074068657457973241607282829860162412203200419656110992977136939130600571615978800127105468737360445548) (2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465) := rfl
  have hBridge8 : q11EdgeS003G025082F04LogP6 = N3.frac (393671178648092183831790462127514171750787252196897808807172399418199701482865619297846234349458588183930200311418672075645794567929635201) (2304921887882789310523323416876408679880448030088374738056801416757851165826048149506025601251562267612364934614419856872673473316077702497968234881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (806920512033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 806920512032 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1906432139809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1906432139808 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-292591115743 : Int) * 1 < (0 : Int) * 1906432139809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292591115742 rfl
  have hBridge16 : q11EdgeS003G025082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G025082F04LogY) = N3.frac (292591115743) (1906432139809) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-292591115743) (1906432139809))
  have hInt18 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-292591115743 : Int) * (2214940034308932894823587074068657457973241607282829860162412203200419656110992977136939130600571615978800127105468737360445548 : Int) * (4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185 : Int) = (-648071775942289375648148211155261268214468893313393823351356853724689622627343803428134309922297642792813656224179314901298191644917062164 : Int) * 1906432139809 * 2197438599842465703033373020838253125963040504204421827224434037341706289822777269179378178743893201999333132303325672535179465 := rfl
  have hBridge22 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogH0) = N3.frac (-648071775942289375648148211155261268214468893313393823351356853724689622627343803428134309922297642792813656224179314901298191644917062164) (4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-648071775942289375648148211155261268214468893313393823351356853724689622627343803428134309922297642792813656224179314901298191644917062164 : Int) * (4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185 : Int) = (-1296143551884578751296296422310522536428937786626787646702713707449379245254687606856268619844595285585627312448358629802596383289834124328 : Int) * 1 * 4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogH0)) = N3.frac (-1296143551884578751296296422310522536428937786626787646702713707449379245254687606856268619844595285585627312448358629802596383289834124328) (4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2304921887882789310523323416876408679880448030088374738056801416757851165826048149506025601251562267612364934614419856872673473316077702497968234881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4394177166808986013844491223237849142475663424302999067248687791535852989266498268733037133333151642348445179643966820084910404592522277376114086499095542477729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (292591115743 : Int) * (393671178648092183831790462127514171750787252196897808807172399418199701482865619297846234349458588183930200311418672075645794567929635201 : Int) * (4394177166808986013844491223237849142475663424302999067248687791535852989266498268733037133333151642348445179643966820084910404592522277376114086499095542477729 : Int) = (115184689396507170425661036347274957051607373858911457802242464286725494717261183147291501945159140084709693411951475325816640729896300568975558069343 : Int) * 1906432139809 * 2304921887882789310523323416876408679880448030088374738056801416757851165826048149506025601251562267612364934614419856872673473316077702497968234881 := rfl
  have hBridge32 : ((-q11EdgeS003G025082F04LogY) * q11EdgeS003G025082F04LogP6) = N3.frac (115184689396507170425661036347274957051607373858911457802242464286725494717261183147291501945159140084709693411951475325816640729896300568975558069343) (4394177166808986013844491223237849142475663424302999067248687791535852989266498268733037133333151642348445179643966820084910404592522277376114086499095542477729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1906432139809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-292591115743 : Int) * (-292591115743 : Int) * (3634483503696722522556481 : Int) = (85609561011733622442049 : Int) * 1906432139809 * 1906432139809 := rfl
  have hBridge37 : (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) = N3.frac (85609561011733622442049) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G025082F04LogY ^ 2) = (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogY) := pow_two q11EdgeS003G025082F04LogY
  have hBridge39 : (q11EdgeS003G025082F04LogY ^ 2) = N3.frac (85609561011733622442049) (3634483503696722522556481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3634483503696722522556481 - (85609561011733622442049 : Int) * 1) * (3634483503696722522556481 : Int) = (3548873942684988900114432 : Int) * 1 * 3634483503696722522556481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G025082F04LogY ^ 2)) = N3.frac (3548873942684988900114432) (3634483503696722522556481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4394177166808986013844491223237849142475663424302999067248687791535852989266498268733037133333151642348445179643966820084910404592522277376114086499095542477729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3634483503696722522556481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4290673167444103737259016558244184363807042439797920946043085125538871172881624578992348220031091581451889888973796713616209386672385735431583020220937234546688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3548873942684988900114432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (115184689396507170425661036347274957051607373858911457802242464286725494717261183147291501945159140084709693411951475325816640729896300568975558069343 : Int) * 3634483503696722522556481 * (4290673167444103737259016558244184363807042439797920946043085125538871172881624578992348220031091581451889888973796713616209386672385735431583020220937234546688 : Int) = (115184689396507170425661036347274957051607373858911457802242464286725494717261183147291501945159140084709693411951475325816640729896300568975558069343 : Int) * 4394177166808986013844491223237849142475663424302999067248687791535852989266498268733037133333151642348445179643966820084910404592522277376114086499095542477729 * (3548873942684988900114432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G025082F04LogY) * q11EdgeS003G025082F04LogP6) / ((1 : Rat) - (q11EdgeS003G025082F04LogY ^ 2))) = N3.frac (115184689396507170425661036347274957051607373858911457802242464286725494717261183147291501945159140084709693411951475325816640729896300568975558069343) (4290673167444103737259016558244184363807042439797920946043085125538871172881624578992348220031091581451889888973796713616209386672385735431583020220937234546688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4290673167444103737259016558244184363807042439797920946043085125538871172881624578992348220031091581451889888973796713616209386672385735431583020220937234546688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2145336583722051868629508279122092181903521219898960473021542562769435586440812289496174110015545790725944944486898356808104693336192867715791510110468617273344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (115184689396507170425661036347274957051607373858911457802242464286725494717261183147291501945159140084709693411951475325816640729896300568975558069343 : Int) * (2145336583722051868629508279122092181903521219898960473021542562769435586440812289496174110015545790725944944486898356808104693336192867715791510110468617273344 : Int) = (115184689396507170425661036347274957051607373858911457802242464286725494717261183147291501945159140084709693411951475325816640729896300568975558069343 : Int) * 1 * 4290673167444103737259016558244184363807042439797920946043085125538871172881624578992348220031091581451889888973796713616209386672385735431583020220937234546688 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G025082F04LogY) * q11EdgeS003G025082F04LogP6) / ((1 : Rat) - (q11EdgeS003G025082F04LogY ^ 2)))) = N3.frac (115184689396507170425661036347274957051607373858911457802242464286725494717261183147291501945159140084709693411951475325816640729896300568975558069343) (2145336583722051868629508279122092181903521219898960473021542562769435586440812289496174110015545790725944944486898356808104693336192867715791510110468617273344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G025082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G025082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G025082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G025082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((403460256017 : Int) * 1099511627776 - (806920512033 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G025082F04LogUp - q11EdgeS003G025082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (806920512033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (806920512033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (806920512033 : Int) = (1 : Int) * 1099511627776 * (806920512033 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G025082F04LogUp - q11EdgeS003G025082F04LogDown) / q11EdgeS003G025082F04LogDown) = N3.frac (1) (806920512033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2145336583722051868629508279122092181903521219898960473021542562769435586440812289496174110015545790725944944486898356808104693336192867715791510110468617273344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1296143551884578751296296422310522536428937786626787646702713707449379245254687606856268619844595285585627312448358629802596383289834124328 : Int) * 2145336583722051868629508279122092181903521219898960473021542562769435586440812289496174110015545790725944944486898356808104693336192867715791510110468617273344 - (115184689396507170425661036347274957051607373858911457802242464286725494717261183147291501945159140084709693411951475325816640729896300568975558069343 : Int) * 4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185) * (2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320 : Int) = (-766641679676763394272658435006425269980629430153017932818595581511768436422525451595643048831101786545079640997175295601029103643454027674576898542920479189274781 : Int) * 4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185 * 2145336583722051868629508279122092181903521219898960473021542562769435586440812289496174110015545790725944944486898356808104693336192867715791510110468617273344 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082F04LogY) * q11EdgeS003G025082F04LogP6) / ((1 : Rat) - (q11EdgeS003G025082F04LogY ^ 2))))) = N3.frac (-766641679676763394272658435006425269980629430153017932818595581511768436422525451595643048831101786545079640997175295601029103643454027674576898542920479189274781) (2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G025082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (236307502193352690531452375639535567293030453584985670694339910507077989801324672161872968394084490612837449157940635882698146896677280636953277032622456832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-766641679676763394272658435006425269980629430153017932818595581511768436422525451595643048831101786545079640997175295601029103643454027674576898542920479189274781 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320) * (236307502193352690531452375639535567293030453584985670694339910507077989801324672161872968394084490612837449157940635882698146896677280636953277032622456832000000000000000000000 : Int) = (909662625363485396373475065691564873342937257157729636693016892422680208087409249413707497035980475246452715167451611531451470331958311239156436709232022093230079124735025943539 : Int) * 2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082F04LogY) * q11EdgeS003G025082F04LogP6) / ((1 : Rat) - (q11EdgeS003G025082F04LogY ^ 2))))) + ((q11EdgeS003G025082F04LogK : Rat) * L2.lo)) = N3.frac (909662625363485396373475065691564873342937257157729636693016892422680208087409249413707497035980475246452715167451611531451470331958311239156436709232022093230079124735025943539) (236307502193352690531452375639535567293030453584985670694339910507077989801324672161872968394084490612837449157940635882698146896677280636953277032622456832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2145336583722051868629508279122092181903521219898960473021542562769435586440812289496174110015545790725944944486898356808104693336192867715791510110468617273344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1296143551884578751296296422310522536428937786626787646702713707449379245254687606856268619844595285585627312448358629802596383289834124328 : Int) * 2145336583722051868629508279122092181903521219898960473021542562769435586440812289496174110015545790725944944486898356808104693336192867715791510110468617273344 + (115184689396507170425661036347274957051607373858911457802242464286725494717261183147291501945159140084709693411951475325816640729896300568975558069343 : Int) * 4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185) * (2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320 : Int) = (-766641679410686761766726871323148276018424279363804899204510113988588343920189558798769715760858417051762027401495903819421195640817587588516444228586940049092451 : Int) * 4189267571996564780540606870255561253811302522278174165235143473098322132226031588668847526758761596878957340408059662738246209289785822185 * 2145336583722051868629508279122092181903521219898960473021542562769435586440812289496174110015545790725944944486898356808104693336192867715791510110468617273344 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F04LogY) * q11EdgeS003G025082F04LogP6) / ((1 : Rat) - (q11EdgeS003G025082F04LogY ^ 2))))) = N3.frac (-766641679410686761766726871323148276018424279363804899204510113988588343920189558798769715760858417051762027401495903819421195640817587588516444228586940049092451) (2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (806920512033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-766641679410686761766726871323148276018424279363804899204510113988588343920189558798769715760858417051762027401495903819421195640817587588516444228586940049092451 : Int) * 806920512033 + (1 : Int) * 2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320) * (2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320 : Int) = (-766641679407615996161876768512393319438969892036275205391032214135058395526918066642970881695246363837649708947726370815025376027586217813191328240426249487085411 : Int) * 2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320 * 806920512033 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F04LogY) * q11EdgeS003G025082F04LogP6) / ((1 : Rat) - (q11EdgeS003G025082F04LogY ^ 2))))) + ((q11EdgeS003G025082F04LogUp - q11EdgeS003G025082F04LogDown) / q11EdgeS003G025082F04LogDown)) = N3.frac (-766641679407615996161876768512393319438969892036275205391032214135058395526918066642970881695246363837649708947726370815025376027586217813191328240426249487085411) (2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G025082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (236307502193352690531452375639535567293030453584985670694339910507077989801324672161872968394084490612837449157940635882698146896677280636953277032622456832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-766641679407615996161876768512393319438969892036275205391032214135058395526918066642970881695246363837649708947726370815025376027586217813191328240426249487085411 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320) * (236307502193352690531452375639535567293030453584985670694339910507077989801324672161872968394084490612837449157940635882698146896677280636953277032622456832000000000000000000000 : Int) = (909662625389153292465474963554879098538942318354157823705513341838898950169399174313062847125043190001857990381823927616860112727088660920444749223280984331108859982304295840781 : Int) * 2477863754198969908267082062386016470098567008983299346339881659998698102339138194368081097067955388288466410882367602113360920803302762211739194177591252950712320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F04LogY) * q11EdgeS003G025082F04LogP6) / ((1 : Rat) - (q11EdgeS003G025082F04LogY ^ 2))))) + ((q11EdgeS003G025082F04LogUp - q11EdgeS003G025082F04LogDown) / q11EdgeS003G025082F04LogDown)) + ((q11EdgeS003G025082F04LogK : Rat) * L2.hi)) = N3.frac (909662625389153292465474963554879098538942318354157823705513341838898950169399174313062847125043190001857990381823927616860112727088660920444749223280984331108859982304295840781) (236307502193352690531452375639535567293030453584985670694339910507077989801324672161872968394084490612837449157940635882698146896677280636953277032622456832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (236307502193352690531452375639535567293030453584985670694339910507077989801324672161872968394084490612837449157940635882698146896677280636953277032622456832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4232555567034 : Int) * 236307502193352690531452375639535567293030453584985670694339910507077989801324672161872968394084490612837449157940635882698146896677280636953277032622456832000000000000000000000 ≤ (909662625363485396373475065691564873342937257157729636693016892422680208087409249413707497035980475246452715167451611531451470331958311239156436709232022093230079124735025943539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21396061503204121720193629632838380902776486409444589303900220879126727113507336464546041258039843222031876456636116513118907492003190299789725983451851834685719862156160139264 rfl
  have hInt115 : (909662625363485396373475065691564873342937257157729636693016892422680208087409249413707497035980475246452715167451611531451470331958311239156436709232022093230079124735025943539 : Int) * 1099511627776 < ((4232555567034 : Int)+1) * 236307502193352690531452375639535567293030453584985670694339910507077989801324672161872968394084490612837449157940635882698146896677280636953277032622456832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214911440690148568811258746006697186390253967175541081390439689627951262687817335697326927136044647390805572701304519369579239404674090337163551049170604997314280137843839860735 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082F04LogY) * q11EdgeS003G025082F04LogP6) / ((1 : Rat) - (q11EdgeS003G025082F04LogY ^ 2))))) + ((q11EdgeS003G025082F04LogK : Rat) * L2.lo))) = N3.frac (4232555567034) 1099511627776 := root129_rdn_cert (4232555567034 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (236307502193352690531452375639535567293030453584985670694339910507077989801324672161872968394084490612837449157940635882698146896677280636953277032622456832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4232555567154 : Int)-1) * 236307502193352690531452375639535567293030453584985670694339910507077989801324672161872968394084490612837449157940635882698146896677280636953277032622456832000000000000000000000 < (909662625389153292465474963554879098538942318354157823705513341838898950169399174313062847125043190001857990381823927616860112727088660920444749223280984331108859982304295840781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122953514194270699395729027963863361451402488994663327724564911984699520078065298681354877227213305826148035840545088480093580560802095588515097835033554903062875254583833133055 rfl
  have hInt119 : (909662625389153292465474963554879098538942318354157823705513341838898950169399174313062847125043190001857990381823927616860112727088660920444749223280984331108859982304295840781 : Int) * 1099511627776 ≤ (4232555567154 : Int) * 236307502193352690531452375639535567293030453584985670694339910507077989801324672161872968394084490612837449157940635882698146896677280636953277032622456832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113353987999081991135723347675672205841627964590322342969774998522378469723259373480518091166871184786689413317395547402604566335875185048438179197588901928937124745416166866944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F04LogY) * q11EdgeS003G025082F04LogP6) / ((1 : Rat) - (q11EdgeS003G025082F04LogY ^ 2))))) + ((q11EdgeS003G025082F04LogUp - q11EdgeS003G025082F04LogDown) / q11EdgeS003G025082F04LogDown)) + ((q11EdgeS003G025082F04LogK : Rat) * L2.hi))) = N3.frac (4232555567154) 1099511627776 := root129_rup_cert (4232555567154 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G025082F04LogPositive.lo = N3.frac (2116277783517) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G025082F04LogPositive.hi = N3.frac (2116277783577) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4232555567034 : Int) * 549755813888 = (2116277783517 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082F04LogY) * q11EdgeS003G025082F04LogP6) / ((1 : Rat) - (q11EdgeS003G025082F04LogY ^ 2))))) + ((q11EdgeS003G025082F04LogK : Rat) * L2.lo))) = q11EdgeS003G025082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4232555567154 : Int) * 549755813888 = (2116277783577 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G025082F04LogY * q11EdgeS003G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F04LogY) * q11EdgeS003G025082F04LogP6) / ((1 : Rat) - (q11EdgeS003G025082F04LogY ^ 2))))) + ((q11EdgeS003G025082F04LogUp - q11EdgeS003G025082F04LogDown) / q11EdgeS003G025082F04LogDown)) + ((q11EdgeS003G025082F04LogK : Rat) * L2.hi))) = q11EdgeS003G025082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G025082F04LogValue : QI := ⟨((2116277783517 : Rat) / 549755813888), ((2116277783577 : Rat) / 549755813888)⟩
theorem q11EdgeS003G025082F04LogValue_exact : logI q11EdgeS003G025082F04LogArgument = q11EdgeS003G025082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082F04LogArgument q11EdgeS003G025082F04LogK q11EdgeS003G025082F04LogPositive q11EdgeS003G025082F04LogValue q11EdgeS003G025082F04LogK_exact q11EdgeS003G025082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F04LogArgument = N3.frac (1233396505298724715585498813560466889318568521) (26259823981464991623302801929116738025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt7 : (0 : Int) * 26259823981464991623302801929116738025000000 < (1233396505298724715585498813560466889318568521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1233396505298724715585498813560466889318568520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082F04LogPositive.lo = N3.frac (2116277783517) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G025082F04LogPositive.hi = N3.frac (2116277783577) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G025082F04LogValue.lo = N3.frac (2116277783517) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G025082F04LogValue.hi = N3.frac (2116277783577) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2116277783517 : Int) * 549755813888 = (2116277783517 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G025082F04LogPositive.lo = q11EdgeS003G025082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2116277783577 : Int) * 549755813888 = (2116277783577 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G025082F04LogPositive.hi = q11EdgeS003G025082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082F04AtanMagnitude : Rat := ((35073263081577492098461 : Rat) / 1806300669650000000000)
def q11EdgeS003G025082F04AtanReduced : Rat := ((1806300669650000000000 : Rat) / 35073263081577492098461)
def q11EdgeS003G025082F04AtanRatio : Rat := ((1806300669650000000000 : Rat) / 35073263081577492098461)
def q11EdgeS003G025082F04AtanDown : Rat := ((56625714719 : Rat) / 1099511627776)
def q11EdgeS003G025082F04AtanUp : Rat := ((1769553585 : Rat) / 34359738368)
def q11EdgeS003G025082F04AtanIndex : Nat := 0
theorem q11EdgeS003G025082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082F04AtanArgument = q11EdgeS003G025082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082F04AtanArgument = N3.frac (35073263081577492098461) (1806300669650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (0 : Int) * 1806300669650000000000 ≤ (35073263081577492098461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35073263081577492098461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082F04AtanMagnitude = N3.frac (35073263081577492098461) (1806300669650000000000) := rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35073263081577492098461 : Int) * 1806300669650000000000 = (35073263081577492098461 : Int) * 1806300669650000000000 := rfl
  have hBridge11 : q11EdgeS003G025082F04AtanArgument = q11EdgeS003G025082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082F04AtanMagnitude = q11EdgeS003G025082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G025082F04AtanMagnitude = N3.frac (35073263081577492098461) (1806300669650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (1 : Int) * 1806300669650000000000 < (35073263081577492098461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33266962411927492098460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35073263081577492098461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35073263081577492098461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1806300669650000000000 * (35073263081577492098461 : Int) = (1806300669650000000000 : Int) * 1 * (35073263081577492098461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082F04AtanMagnitude) = N3.frac (1806300669650000000000) (35073263081577492098461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082F04AtanReduced = N3.frac (1806300669650000000000) (35073263081577492098461) := rfl
  have hInt14 : (35073263081577492098461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35073263081577492098461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1806300669650000000000 : Int) * 35073263081577492098461 = (1806300669650000000000 : Int) * 35073263081577492098461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082F04AtanMagnitude) = q11EdgeS003G025082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082F04AtanIndex_exact : atIdx q11EdgeS003G025082F04AtanReduced = q11EdgeS003G025082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G025082F04AtanReduced = N3.frac (1806300669650000000000) (35073263081577492098461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (35073263081577492098461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35073263081577492098460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1806300669650000000000 : Int) * 8 < (1 : Int) * 35073263081577492098461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20622857724377492098460 rfl
  have hBridge13 : q11EdgeS003G025082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G025082F04AtanIndex]
theorem q11EdgeS003G025082F04AtanRatio_exact : (q11EdgeS003G025082F04AtanReduced - (q11EdgeS003G025082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082F04AtanReduced * ((q11EdgeS003G025082F04AtanIndex : Rat) / 4)) = q11EdgeS003G025082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G025082F04AtanReduced = N3.frac (1806300669650000000000) (35073263081577492098461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G025082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G025082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G025082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35073263081577492098461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35073263081577492098461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1806300669650000000000 : Int) * 1 - (0 : Int) * 35073263081577492098461) * (35073263081577492098461 : Int) = (1806300669650000000000 : Int) * 35073263081577492098461 * 1 := rfl
  have hBridge16 : (q11EdgeS003G025082F04AtanReduced - ((q11EdgeS003G025082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1806300669650000000000) (35073263081577492098461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35073263081577492098461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806300669650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 35073263081577492098461 * 1 := rfl
  have hBridge22 : (q11EdgeS003G025082F04AtanReduced * ((q11EdgeS003G025082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082F04AtanReduced * ((q11EdgeS003G025082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35073263081577492098461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35073263081577492098461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1806300669650000000000 : Int) * 1 * (35073263081577492098461 : Int) = (1806300669650000000000 : Int) * 35073263081577492098461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082F04AtanReduced - ((q11EdgeS003G025082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082F04AtanReduced * ((q11EdgeS003G025082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1806300669650000000000) (35073263081577492098461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082F04AtanRatio = N3.frac (1806300669650000000000) (35073263081577492098461) := rfl
  have hInt35 : (35073263081577492098461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35073263081577492098461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1806300669650000000000 : Int) * 35073263081577492098461 = (1806300669650000000000 : Int) * 35073263081577492098461 := rfl
  have hBridge38 : ((q11EdgeS003G025082F04AtanReduced - ((q11EdgeS003G025082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082F04AtanReduced * ((q11EdgeS003G025082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082F04AtanDown_exact : rdn q11EdgeS003G025082F04AtanRatio = q11EdgeS003G025082F04AtanDown := by
  have hBridge1 : q11EdgeS003G025082F04AtanRatio = N3.frac (1806300669650000000000) (35073263081577492098461) := rfl
  have hInt2 : 0 < (35073263081577492098461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56625714719 : Int) * 35073263081577492098461 ≤ (1806300669650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17908448139470755052541 rfl
  have hInt4 : (1806300669650000000000 : Int) * 1099511627776 < ((56625714719 : Int)+1) * 35073263081577492098461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17164814942106737045919 rfl
  have hBridge5 : (rdn q11EdgeS003G025082F04AtanRatio) = N3.frac (56625714719) 1099511627776 := root129_rdn_cert (56625714719 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56625714719 : Int) * 1099511627776 = (56625714719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082F04AtanRatio) = q11EdgeS003G025082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082F04AtanUp_exact : rup q11EdgeS003G025082F04AtanRatio = q11EdgeS003G025082F04AtanUp := by
  have hBridge1 : q11EdgeS003G025082F04AtanRatio = N3.frac (1806300669650000000000) (35073263081577492098461) := rfl
  have hInt2 : 0 < (35073263081577492098461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56625714720 : Int)-1) * 35073263081577492098461 < (1806300669650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17908448139470755052540 rfl
  have hInt4 : (1806300669650000000000 : Int) * 1099511627776 ≤ (56625714720 : Int) * 35073263081577492098461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17164814942106737045920 rfl
  have hBridge5 : (rup q11EdgeS003G025082F04AtanRatio) = N3.frac (56625714720) 1099511627776 := root129_rup_cert (56625714720 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082F04AtanUp = N3.frac (1769553585) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56625714720 : Int) * 34359738368 = (1769553585 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082F04AtanRatio) = q11EdgeS003G025082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082F04AtanH0 : Rat := ((1277085402683512418359863968962648797179082656809007220961941722169561202723247088579962995323779411719100782404583307427859 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G025082F04AtanH1 : Rat := ((351878052175898523190411620010541761436043484441437607401788699488255625044003975039291509157696301 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G025082F04AtanH2 : Rat := ((174587155781021692678867160497364828920374824749063272588129328852047415699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G025082F04AtanH3 : Rat := ((144390828085118262976206363495669315957265273462975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G025082F04AtanH4 : Rat := ((13269325771653982762527287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G025082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082F04AtanP1 : Rat := ((3206471567437573248961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G025082F04AtanP2 : Rat := ((10281459912785567851737987931980285287579521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G025082F04AtanP3 : Rat := ((32967208882096114902646990466280219309073775245865246223618127681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G025082F04AtanP4 : Rat := ((105708417938216616496217281750074409306268473310534364791460802646566966188950898589441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G025082F04AtanP5 : Rat := ((338951036557699519361816574832087937716846045822373632250040785550055197889660540674299253839929130418820801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G025082F04AtanP6 : Rat := ((1086836861475756970068482096895555975468951244787838720992611924825105402571653241387452118659301340197699544702016079556018437761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G025082F04AtanH6_exact : hsum (-q11EdgeS003G025082F04AtanDown ^ 2) 6 0 = q11EdgeS003G025082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge8 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (-3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082F04AtanH5_exact : hsum (-q11EdgeS003G025082F04AtanDown ^ 2) 5 1 = q11EdgeS003G025082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge8 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (-3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3206471567437573248961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH6)) = q11EdgeS003G025082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F04AtanDown ^ 2) 5 0 q11EdgeS003G025082F04AtanH6 q11EdgeS003G025082F04AtanH5 q11EdgeS003G025082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d1df838a301e1cb9 : q11EdgeS003G025082F04AtanH4 = N3.frac (13269325771653982762527287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanH4_exact : hsum (-q11EdgeS003G025082F04AtanDown ^ 2) 4 2 = q11EdgeS003G025082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge8 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (-3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F04AtanH4 = N3.frac (13269325771653982762527287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1df838a301e1cb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3206471567437573248961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3206471567437573248961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH5) = N3.frac (-3206471567437573248961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3206471567437573248961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13269325771653982762527287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH5)) = N3.frac (13269325771653982762527287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13269325771653982762527287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13269325771653982762527287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH5)) = q11EdgeS003G025082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F04AtanDown ^ 2) 4 1 q11EdgeS003G025082F04AtanH5 q11EdgeS003G025082F04AtanH4 q11EdgeS003G025082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e714796bcfae93e : q11EdgeS003G025082F04AtanH3 = N3.frac (144390828085118262976206363495669315957265273462975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanH3_exact : hsum (-q11EdgeS003G025082F04AtanDown ^ 2) 3 3 = q11EdgeS003G025082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge8 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (-3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F04AtanH3 = N3.frac (144390828085118262976206363495669315957265273462975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e714796bcfae93e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F04AtanH4 = N3.frac (13269325771653982762527287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1df838a301e1cb9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3206471567437573248961 : Int) * (13269325771653982762527287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-42547715805875132279776420463243284096006898807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH4) = N3.frac (-42547715805875132279776420463243284096006898807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-42547715805875132279776420463243284096006898807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144390828085118262976206363495669315957265273462975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH4)) = N3.frac (144390828085118262976206363495669315957265273462975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144390828085118262976206363495669315957265273462975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144390828085118262976206363495669315957265273462975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH4)) = q11EdgeS003G025082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F04AtanDown ^ 2) 3 2 q11EdgeS003G025082F04AtanH4 q11EdgeS003G025082F04AtanH3 q11EdgeS003G025082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d1214f803ff4672b : q11EdgeS003G025082F04AtanH2 = N3.frac (174587155781021692678867160497364828920374824749063272588129328852047415699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanH2_exact : hsum (-q11EdgeS003G025082F04AtanDown ^ 2) 2 4 = q11EdgeS003G025082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge8 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (-3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F04AtanH2 = N3.frac (174587155781021692678867160497364828920374824749063272588129328852047415699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1214f803ff4672b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F04AtanH3 = N3.frac (144390828085118262976206363495669315957265273462975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e714796bcfae93e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3206471567437573248961 : Int) * (144390828085118262976206363495669315957265273462975 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-66140726407671189975858415236820829309216208324600853181937015184388425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH3) = N3.frac (-66140726407671189975858415236820829309216208324600853181937015184388425) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-66140726407671189975858415236820829309216208324600853181937015184388425 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174587155781021692678867160497364828920374824749063272588129328852047415699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH3)) = N3.frac (174587155781021692678867160497364828920374824749063272588129328852047415699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174587155781021692678867160497364828920374824749063272588129328852047415699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174587155781021692678867160497364828920374824749063272588129328852047415699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH3)) = q11EdgeS003G025082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F04AtanDown ^ 2) 2 3 q11EdgeS003G025082F04AtanH3 q11EdgeS003G025082F04AtanH2 q11EdgeS003G025082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5321e53faf7704e9 : q11EdgeS003G025082F04AtanH1 = N3.frac (351878052175898523190411620010541761436043484441437607401788699488255625044003975039291509157696301) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanH1_exact : hsum (-q11EdgeS003G025082F04AtanDown ^ 2) 1 5 = q11EdgeS003G025082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge8 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (-3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F04AtanH1 = N3.frac (351878052175898523190411620010541761436043484441437607401788699488255625044003975039291509157696301) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5321e53faf7704e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F04AtanH2 = N3.frac (174587155781021692678867160497364828920374824749063272588129328852047415699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1214f803ff4672b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3206471567437573248961 : Int) * (174587155781021692678867160497364828920374824749063272588129328852047415699 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-559808751051640404766961507434337473402761747410099639473165802410629709801715714497235186838739 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH2) = N3.frac (-559808751051640404766961507434337473402761747410099639473165802410629709801715714497235186838739) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-559808751051640404766961507434337473402761747410099639473165802410629709801715714497235186838739 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351878052175898523190411620010541761436043484441437607401788699488255625044003975039291509157696301 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH2)) = N3.frac (351878052175898523190411620010541761436043484441437607401788699488255625044003975039291509157696301) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351878052175898523190411620010541761436043484441437607401788699488255625044003975039291509157696301 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351878052175898523190411620010541761436043484441437607401788699488255625044003975039291509157696301 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH2)) = q11EdgeS003G025082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F04AtanDown ^ 2) 1 4 q11EdgeS003G025082F04AtanH2 q11EdgeS003G025082F04AtanH1 q11EdgeS003G025082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e77d34ffc49982a2 : q11EdgeS003G025082F04AtanH0 = N3.frac (1277085402683512418359863968962648797179082656809007220961941722169561202723247088579962995323779411719100782404583307427859) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanH0_exact : hsum (-q11EdgeS003G025082F04AtanDown ^ 2) 0 6 = q11EdgeS003G025082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge8 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (-3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F04AtanH0 = N3.frac (1277085402683512418359863968962648797179082656809007220961941722169561202723247088579962995323779411719100782404583307427859) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e77d34ffc49982a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F04AtanH1 = N3.frac (351878052175898523190411620010541761436043484441437607401788699488255625044003975039291509157696301) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5321e53faf7704e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3206471567437573248961 : Int) * (351878052175898523190411620010541761436043484441437607401788699488255625044003975039291509157696301 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1128286969507333519816021178842080614121710641458417889234659318059370175089302761711454549888814841671287721926701793261 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH1) = N3.frac (-1128286969507333519816021178842080614121710641458417889234659318059370175089302761711454549888814841671287721926701793261) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1128286969507333519816021178842080614121710641458417889234659318059370175089302761711454549888814841671287721926701793261 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277085402683512418359863968962648797179082656809007220961941722169561202723247088579962995323779411719100782404583307427859 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH1)) = N3.frac (1277085402683512418359863968962648797179082656809007220961941722169561202723247088579962995323779411719100782404583307427859) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277085402683512418359863968962648797179082656809007220961941722169561202723247088579962995323779411719100782404583307427859 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277085402683512418359863968962648797179082656809007220961941722169561202723247088579962995323779411719100782404583307427859 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082F04AtanDown ^ 2)) * q11EdgeS003G025082F04AtanH1)) = q11EdgeS003G025082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F04AtanDown ^ 2) 0 5 q11EdgeS003G025082F04AtanH1 q11EdgeS003G025082F04AtanH0 q11EdgeS003G025082F04AtanH1_exact hBridge33
theorem q11EdgeS003G025082F04AtanP0_exact : (q11EdgeS003G025082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G025082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_717b355bb12529d5 : q11EdgeS003G025082F04AtanP1 = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanP1_exact : (q11EdgeS003G025082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G025082F04AtanP1 = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_717b355bb12529d5
  have hBridge2 : q11EdgeS003G025082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge10 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3206471567437573248961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F04AtanP0 * (q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3206471567437573248961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3206471567437573248961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F04AtanP0 * (q11EdgeS003G025082F04AtanDown ^ 2)) = q11EdgeS003G025082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F04AtanDown ^ 2) 0 q11EdgeS003G025082F04AtanP0 q11EdgeS003G025082F04AtanP1 q11EdgeS003G025082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_935e398345b84fa5 : q11EdgeS003G025082F04AtanP2 = N3.frac (10281459912785567851737987931980285287579521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanP2_exact : (q11EdgeS003G025082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G025082F04AtanP2 = N3.frac (10281459912785567851737987931980285287579521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_935e398345b84fa5
  have hBridge2 : q11EdgeS003G025082F04AtanP1 = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_717b355bb12529d5
  have hBridge3 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge10 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3206471567437573248961 : Int) * (3206471567437573248961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10281459912785567851737987931980285287579521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F04AtanP1 * (q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (10281459912785567851737987931980285287579521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10281459912785567851737987931980285287579521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10281459912785567851737987931980285287579521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F04AtanP1 * (q11EdgeS003G025082F04AtanDown ^ 2)) = q11EdgeS003G025082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F04AtanDown ^ 2) 1 q11EdgeS003G025082F04AtanP1 q11EdgeS003G025082F04AtanP2 q11EdgeS003G025082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cd5ca606640f18e9 : q11EdgeS003G025082F04AtanP3 = N3.frac (32967208882096114902646990466280219309073775245865246223618127681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanP3_exact : (q11EdgeS003G025082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G025082F04AtanP3 = N3.frac (32967208882096114902646990466280219309073775245865246223618127681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd5ca606640f18e9
  have hBridge2 : q11EdgeS003G025082F04AtanP2 = N3.frac (10281459912785567851737987931980285287579521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_935e398345b84fa5
  have hBridge3 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge10 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10281459912785567851737987931980285287579521 : Int) * (3206471567437573248961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (32967208882096114902646990466280219309073775245865246223618127681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F04AtanP2 * (q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (32967208882096114902646990466280219309073775245865246223618127681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32967208882096114902646990466280219309073775245865246223618127681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (32967208882096114902646990466280219309073775245865246223618127681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F04AtanP2 * (q11EdgeS003G025082F04AtanDown ^ 2)) = q11EdgeS003G025082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F04AtanDown ^ 2) 2 q11EdgeS003G025082F04AtanP2 q11EdgeS003G025082F04AtanP3 q11EdgeS003G025082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_04cc62751d1803f5 : q11EdgeS003G025082F04AtanP4 = N3.frac (105708417938216616496217281750074409306268473310534364791460802646566966188950898589441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanP4_exact : (q11EdgeS003G025082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G025082F04AtanP4 = N3.frac (105708417938216616496217281750074409306268473310534364791460802646566966188950898589441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_04cc62751d1803f5
  have hBridge2 : q11EdgeS003G025082F04AtanP3 = N3.frac (32967208882096114902646990466280219309073775245865246223618127681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd5ca606640f18e9
  have hBridge3 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge10 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32967208882096114902646990466280219309073775245865246223618127681 : Int) * (3206471567437573248961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (105708417938216616496217281750074409306268473310534364791460802646566966188950898589441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F04AtanP3 * (q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (105708417938216616496217281750074409306268473310534364791460802646566966188950898589441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105708417938216616496217281750074409306268473310534364791460802646566966188950898589441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (105708417938216616496217281750074409306268473310534364791460802646566966188950898589441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F04AtanP3 * (q11EdgeS003G025082F04AtanDown ^ 2)) = q11EdgeS003G025082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F04AtanDown ^ 2) 3 q11EdgeS003G025082F04AtanP3 q11EdgeS003G025082F04AtanP4 q11EdgeS003G025082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_16a965a12dd99a6b : q11EdgeS003G025082F04AtanP5 = N3.frac (338951036557699519361816574832087937716846045822373632250040785550055197889660540674299253839929130418820801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanP5_exact : (q11EdgeS003G025082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G025082F04AtanP5 = N3.frac (338951036557699519361816574832087937716846045822373632250040785550055197889660540674299253839929130418820801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16a965a12dd99a6b
  have hBridge2 : q11EdgeS003G025082F04AtanP4 = N3.frac (105708417938216616496217281750074409306268473310534364791460802646566966188950898589441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_04cc62751d1803f5
  have hBridge3 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge10 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105708417938216616496217281750074409306268473310534364791460802646566966188950898589441 : Int) * (3206471567437573248961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (338951036557699519361816574832087937716846045822373632250040785550055197889660540674299253839929130418820801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F04AtanP4 * (q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (338951036557699519361816574832087937716846045822373632250040785550055197889660540674299253839929130418820801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (338951036557699519361816574832087937716846045822373632250040785550055197889660540674299253839929130418820801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (338951036557699519361816574832087937716846045822373632250040785550055197889660540674299253839929130418820801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F04AtanP4 * (q11EdgeS003G025082F04AtanDown ^ 2)) = q11EdgeS003G025082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F04AtanDown ^ 2) 4 q11EdgeS003G025082F04AtanP4 q11EdgeS003G025082F04AtanP5 q11EdgeS003G025082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_956af1a41d77d4d6 : q11EdgeS003G025082F04AtanP6 = N3.frac (1086836861475756970068482096895555975468951244787838720992611924825105402571653241387452118659301340197699544702016079556018437761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanP6_exact : (q11EdgeS003G025082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G025082F04AtanP6 = N3.frac (1086836861475756970068482096895555975468951244787838720992611924825105402571653241387452118659301340197699544702016079556018437761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_956af1a41d77d4d6
  have hBridge2 : q11EdgeS003G025082F04AtanP5 = N3.frac (338951036557699519361816574832087937716846045822373632250040785550055197889660540674299253839929130418820801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16a965a12dd99a6b
  have hBridge3 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56625714719 : Int) * (56625714719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3206471567437573248961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F04AtanDown ^ 2) = (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanDown) := pow_two q11EdgeS003G025082F04AtanDown
  have hBridge10 : (q11EdgeS003G025082F04AtanDown ^ 2) = N3.frac (3206471567437573248961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (338951036557699519361816574832087937716846045822373632250040785550055197889660540674299253839929130418820801 : Int) * (3206471567437573248961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1086836861475756970068482096895555975468951244787838720992611924825105402571653241387452118659301340197699544702016079556018437761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F04AtanP5 * (q11EdgeS003G025082F04AtanDown ^ 2)) = N3.frac (1086836861475756970068482096895555975468951244787838720992611924825105402571653241387452118659301340197699544702016079556018437761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1086836861475756970068482096895555975468951244787838720992611924825105402571653241387452118659301340197699544702016079556018437761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1086836861475756970068482096895555975468951244787838720992611924825105402571653241387452118659301340197699544702016079556018437761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F04AtanP5 * (q11EdgeS003G025082F04AtanDown ^ 2)) = q11EdgeS003G025082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F04AtanDown ^ 2) 5 q11EdgeS003G025082F04AtanP5 q11EdgeS003G025082F04AtanP6 q11EdgeS003G025082F04AtanP5_exact hBridge19
def q11EdgeS003G025082F04AtanSeries : QI := ⟨((1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143 : Rat) / (6435 * 2 ^ 520)), ((1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G025082F04AtanShifted : QI := ⟨((1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143 : Rat) / (6435 * 2 ^ 520)), ((1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G025082F04AtanPositive : QI := ⟨((640076136937243896775669129833308260432338104606227987430336890254969270934247261004368936622168806028597057040923565259539573233482321822966536149572027576460695081249093651 : Rat) / (122737884521484375 * 2 ^ 520)), ((640076136937627054752948902892116242465503894693502837630483767637784904428876305846986089559203193816974200754923346637052924094395932992136488044232025362168260096663013357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G025082F04AtanValue : QI := ⟨((208816636915 : Rat) / 137438953472), ((835266547661 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d65124c419e1605a : q11EdgeS003G025082F04AtanSeries.lo = N3.frac (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7aa771315ce30f42 : q11EdgeS003G025082F04AtanSeries.hi = N3.frac (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanSeries_exact : atser q11EdgeS003G025082F04AtanRatio = q11EdgeS003G025082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082F04AtanRatio q11EdgeS003G025082F04AtanDown q11EdgeS003G025082F04AtanUp q11EdgeS003G025082F04AtanH0 q11EdgeS003G025082F04AtanP6 q11EdgeS003G025082F04AtanSeries
    q11EdgeS003G025082F04AtanDown_exact q11EdgeS003G025082F04AtanUp_exact q11EdgeS003G025082F04AtanH0_exact q11EdgeS003G025082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F04AtanDown = N3.frac (56625714719) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082F04AtanUp = N3.frac (1769553585) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G025082F04AtanH0 = N3.frac (1277085402683512418359863968962648797179082656809007220961941722169561202723247088579962995323779411719100782404583307427859) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e77d34ffc49982a2
  have hBridge7 : q11EdgeS003G025082F04AtanP6 = N3.frac (1086836861475756970068482096895555975468951244787838720992611924825105402571653241387452118659301340197699544702016079556018437761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_956af1a41d77d4d6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (56625714719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56625714719 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G025082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (56625714719 : Int) * (1277085402683512418359863968962648797179082656809007220961941722169561202723247088579962995323779411719100782404583307427859 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (72315873684155811246939434986126021155651226478587425763801908715877130410817115547276307392781064004891446267651629204479417406956621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanH0) = N3.frac (72315873684155811246939434986126021155651226478587425763801908715877130410817115547276307392781064004891446267651629204479417406956621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56625714719 : Int) * (1086836861475756970068482096895555975468951244787838720992611924825105402571653241387452118659301340197699544702016079556018437761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (61542914064019535521673689112166668205800595429476091095509479361823892495128085402997507417473734445889301478372550385089908236158443104159 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanP6) = N3.frac (61542914064019535521673689112166668205800595429476091095509479361823892495128085402997507417473734445889301478372550385089908236158443104159) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (61542914064019535521673689112166668205800595429476091095509479361823892495128085402997507417473734445889301478372550385089908236158443104159 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (61542914064019535521673689112166668205800595429476091095509479361823892495128085402997507417473734445889301478372550385089908236158443104159 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanP6) / (13 : Rat)) = N3.frac (61542914064019535521673689112166668205800595429476091095509479361823892495128085402997507417473734445889301478372550385089908236158443104159) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((72315873684155811246939434986126021155651226478587425763801908715877130410817115547276307392781064004891446267651629204479417406956621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (61542914064019535521673689112166668205800595429476091095509479361823892495128085402997507417473734445889301478372550385089908236158443104159 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanH0) - ((q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanP6) / (13 : Rat))) = N3.frac (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((72315873684155811246939434986126021155651226478587425763801908715877130410817115547276307392781064004891446267651629204479417406956621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (61542914064019535521673689112166668205800595429476091095509479361823892495128085402997507417473734445889301478372550385089908236158443104159 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1136518849241958774011279989975918800661651445045621609798217360234582991673601820951581832737243474818239387117734247310743242423647040275411913414298022845553 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanH0) + ((q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanP6) / (13 : Rat))) = N3.frac (1136518849241958774011279989975918800661651445045621609798217360234582991673601820951581832737243474818239387117734247310743242423647040275411913414298022845553) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1769553585 : Int) * 1099511627776 - (56625714719 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G025082F04AtanUp - q11EdgeS003G025082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1136518849241958774011279989975918800661651445045621609798217360234582991673601820951581832737243474818239387117734247310743242423647040275411913414298022845553 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanH0) + ((q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G025082F04AtanUp - q11EdgeS003G025082F04AtanDown)) = N3.frac (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G025082F04AtanSeries.lo = N3.frac (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d65124c419e1605a
  have hBridge52 : q11EdgeS003G025082F04AtanSeries.hi = N3.frac (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7aa771315ce30f42
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanH0) - ((q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanP6) / (13 : Rat))) = q11EdgeS003G025082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanH0) + ((q11EdgeS003G025082F04AtanDown * q11EdgeS003G025082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G025082F04AtanUp - q11EdgeS003G025082F04AtanDown)) = q11EdgeS003G025082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f85b17d319abb340 : q11EdgeS003G025082F04AtanShifted.lo = N3.frac (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_202ca4ecf92f9ef0 : q11EdgeS003G025082F04AtanShifted.hi = N3.frac (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanShifted_exact : atanS q11EdgeS003G025082F04AtanReduced = q11EdgeS003G025082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082F04AtanReduced q11EdgeS003G025082F04AtanRatio q11EdgeS003G025082F04AtanIndex q11EdgeS003G025082F04AtanSeries q11EdgeS003G025082F04AtanShifted
    q11EdgeS003G025082F04AtanIndex_exact q11EdgeS003G025082F04AtanRatio_exact q11EdgeS003G025082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F04AtanSeries.lo = N3.frac (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d65124c419e1605a
  have hBridge5 : q11EdgeS003G025082F04AtanSeries.hi = N3.frac (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7aa771315ce30f42
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G025082F04AtanSeries.lo) = N3.frac (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G025082F04AtanSeries.hi) = N3.frac (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G025082F04AtanShifted.lo = N3.frac (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f85b17d319abb340
  have hBridge17 : q11EdgeS003G025082F04AtanShifted.hi = N3.frac (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_202ca4ecf92f9ef0
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G025082F04AtanSeries.lo) = q11EdgeS003G025082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G025082F04AtanSeries.hi) = q11EdgeS003G025082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G025082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_59710bae93f8ee7a : q11EdgeS003G025082F04AtanPositive.lo = N3.frac (640076136937243896775669129833308260432338104606227987430336890254969270934247261004368936622168806028597057040923565259539573233482321822966536149572027576460695081249093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d609913fc72b30eb : q11EdgeS003G025082F04AtanPositive.hi = N3.frac (640076136937627054752948902892116242465503894693502837630483767637784904428876305846986089559203193816974200754923346637052924094395932992136488044232025362168260096663013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F04AtanPositive_exact : atanP q11EdgeS003G025082F04AtanMagnitude = q11EdgeS003G025082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082F04AtanMagnitude q11EdgeS003G025082F04AtanReduced q11EdgeS003G025082F04AtanShifted q11EdgeS003G025082F04AtanPositive
    q11EdgeS003G025082F04AtanReduced_exact q11EdgeS003G025082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F04AtanMagnitude = N3.frac (35073263081577492098461) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (1 : Int) * 1806300669650000000000 < (35073263081577492098461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33266962411927492098460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082F04AtanShifted.lo = N3.frac (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f85b17d319abb340
  have hBridge24 : q11EdgeS003G025082F04AtanShifted.hi = N3.frac (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_202ca4ecf92f9ef0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1136518849262047225932563399984859378835370470223113838846266449590361666708791088090887024502717644591452957952147733612509494041979247998908133530244000128113 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (640076136937243896775669129833308260432338104606227987430336890254969270934247261004368936622168806028597057040923565259539573233482321822966536149572027576460695081249093651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082F04AtanShifted.hi) = N3.frac (640076136937243896775669129833308260432338104606227987430336890254969270934247261004368936622168806028597057040923565259539573233482321822966536149572027576460695081249093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1136518849241958713083795066596578634204699224000620086055627885053252807119217252745928262560438925850707043818737145880334778834822159036402759617439349728143 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (640076136937627054752948902892116242465503894693502837630483767637784904428876305846986089559203193816974200754923346637052924094395932992136488044232025362168260096663013357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082F04AtanShifted.lo) = N3.frac (640076136937627054752948902892116242465503894693502837630483767637784904428876305846986089559203193816974200754923346637052924094395932992136488044232025362168260096663013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082F04AtanPositive.lo = N3.frac (640076136937243896775669129833308260432338104606227987430336890254969270934247261004368936622168806028597057040923565259539573233482321822966536149572027576460695081249093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59710bae93f8ee7a
  have hBridge46 : q11EdgeS003G025082F04AtanPositive.hi = N3.frac (640076136937627054752948902892116242465503894693502837630483767637784904428876305846986089559203193816974200754923346637052924094395932992136488044232025362168260096663013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d609913fc72b30eb
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (640076136937243896775669129833308260432338104606227987430336890254969270934247261004368936622168806028597057040923565259539573233482321822966536149572027576460695081249093651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (640076136937243896775669129833308260432338104606227987430336890254969270934247261004368936622168806028597057040923565259539573233482321822966536149572027576460695081249093651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082F04AtanShifted.hi) = q11EdgeS003G025082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (640076136937627054752948902892116242465503894693502837630483767637784904428876305846986089559203193816974200754923346637052924094395932992136488044232025362168260096663013357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (640076136937627054752948902892116242465503894693502837630483767637784904428876305846986089559203193816974200754923346637052924094395932992136488044232025362168260096663013357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082F04AtanShifted.lo) = q11EdgeS003G025082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082F04AtanValue_exact : atanI q11EdgeS003G025082F04AtanArgument = q11EdgeS003G025082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082F04AtanArgument q11EdgeS003G025082F04AtanMagnitude q11EdgeS003G025082F04AtanPositive q11EdgeS003G025082F04AtanValue
    q11EdgeS003G025082F04AtanMagnitude_exact q11EdgeS003G025082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F04AtanArgument = N3.frac (35073263081577492098461) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (0 : Int) * 1806300669650000000000 ≤ (35073263081577492098461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35073263081577492098461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082F04AtanPositive.lo = N3.frac (640076136937243896775669129833308260432338104606227987430336890254969270934247261004368936622168806028597057040923565259539573233482321822966536149572027576460695081249093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59710bae93f8ee7a
  have hBridge10 : q11EdgeS003G025082F04AtanPositive.hi = N3.frac (640076136937627054752948902892116242465503894693502837630483767637784904428876305846986089559203193816974200754923346637052924094395932992136488044232025362168260096663013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d609913fc72b30eb
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1670533095320 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (640076136937243896775669129833308260432338104606227987430336890254969270934247261004368936622168806028597057040923565259539573233482321822966536149572027576460695081249093651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142541451627672239315905545782946313433643138603957960920982999617485691884515164112079826594518757438705247303995810376511322181656080365867306194933965668587535535676850176 rfl
  have hInt13 : (640076136937243896775669129833308260432338104606227987430336890254969270934247261004368936622168806028597057040923565259539573233482321822966536149572027576460695081249093651 : Int) * 1099511627776 < ((1670533095320 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 278743919608561219354791968198765697456638692721784477485516599456486727712766451101397034287825107586613868943221170762374938735799369720096075305818725531412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G025082F04AtanPositive.lo) = N3.frac (1670533095320) 1099511627776 := root129_rdn_cert (1670533095320 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1670533095322 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (640076136937627054752948902892116242465503894693502837630483767637784904428876305846986089559203193816974200754923346637052924094395932992136488044232025362168260096663013357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142542731685681681095042931309114179880056954748268067977579274323721720481317110676021916998344790786771953154614797492960652392588944765133372130061712483696921888300204031 rfl
  have hInt17 : (640076136937627054752948902892116242465503894693502837630483767637784904428876305846986089559203193816974200754923346637052924094395932992136488044232025362168260096663013357 : Int) * 1099511627776 ≤ (1670533095322 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 278742639550551777575654582672597831010224876577474370428920324750250699115964504537454943883999074238547163092602183645925608524866505320830009370690978716303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G025082F04AtanPositive.hi) = N3.frac (1670533095322) 1099511627776 := root129_rup_cert (1670533095322 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082F04AtanValue.lo = N3.frac (208816636915) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G025082F04AtanValue.hi = N3.frac (835266547661) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670533095320 : Int) * 137438953472 = (208816636915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082F04AtanPositive.lo) = q11EdgeS003G025082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670533095322 : Int) * 549755813888 = (835266547661 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082F04AtanPositive.hi) = q11EdgeS003G025082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082F04 : EV := ⟨⟨((7547914911743 : Rat) / 1099511627776), ((1886978728039 : Rat) / 274877906944)⟩, ⟨((2116277783517 : Rat) / 1099511627776), ((2116277783577 : Rat) / 1099511627776)⟩, ⟨((208816636915 : Rat) / 137438953472), ((835266547661 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G025082F04AtU_exact : edge q11EdgeS003G025082F04U q11EdgeS003G025082Y = q11EdgeS003G025082F04 := by
  refine q11Edge082_exact q11EdgeS003G025082F04U q11EdgeS003G025082Y q11EdgeS003G025082F04LogArgument q11EdgeS003G025082F04AtanArgument q11EdgeS003G025082F04LogValue q11EdgeS003G025082F04AtanValue q11EdgeS003G025082F04
    q11EdgeS003G025082F04LogArgument_exact q11EdgeS003G025082F04AtanArgument_exact q11EdgeS003G025082F04LogValue_exact q11EdgeS003G025082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F04U = N3.frac (35073263081577492098461) (5124434015719686445000) := rfl
  have hBridge5 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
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
  have hInt17 : 0 < (5124434015719686445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5124434015719686444999 rfl
  have hInt18 : (0 : Int) * 5124434015719686445000 ≤ (35073263081577492098461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35073263081577492098461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082F04LogValue.lo = N3.frac (2116277783517) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G025082F04LogValue.hi = N3.frac (2116277783577) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2116277783517 : Int) * (1099511627776 : Int) = (2116277783517 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.lo) = N3.frac (2116277783517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2116277783577 : Int) * (1099511627776 : Int) = (2116277783577 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.hi) = N3.frac (2116277783577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082F04AtanValue.lo = N3.frac (208816636915) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G025082F04AtanValue.hi = N3.frac (835266547661) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2116277783517 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1016766155741 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.lo) - (1 : Rat)) = N3.frac (1016766155741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35073263081577492098461 : Int) * (1016766155741 : Int) * (5634374786054656815270272696320000 : Int) = (35661306872748285918943994032414601 : Int) * 5124434015719686445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.lo) - (1 : Rat))) = N3.frac (35661306872748285918943994032414601) (5634374786054656815270272696320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1100463825401300159232475136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (208816636915 : Int) * (1100463825401300159232475136 : Int) = (589352548583789703327734375 : Int) * 1024886803143937289 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082F04AtanValue.lo) = N3.frac (589352548583789703327734375) (1100463825401300159232475136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1100463825401300159232475136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35661306872748285918943994032414601 : Int) * 1100463825401300159232475136 + (589352548583789703327734375 : Int) * 5634374786054656815270272696320000) * (5634374786054656815270272696320000 : Int) = (38678791921497289199981994032414601 : Int) * 5634374786054656815270272696320000 * 1100463825401300159232475136 := rfl
  have hBridge57 : ((q11EdgeS003G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F04AtanValue.lo)) = N3.frac (38678791921497289199981994032414601) (5634374786054656815270272696320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2116277783577 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1016766155801 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.hi) - (1 : Rat)) = N3.frac (1016766155801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (35073263081577492098461 : Int) * (1016766155801 : Int) * (5634374786054656815270272696320000 : Int) = (35661306874852681703838643558322261 : Int) * 5124434015719686445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.hi) - (1 : Rat))) = N3.frac (35661306874852681703838643558322261) (5634374786054656815270272696320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (835266547661 : Int) * (4401855301605200636929900544 : Int) = (2357410194337981158107265625 : Int) * 1024886803143937289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082F04AtanValue.hi) = N3.frac (2357410194337981158107265625) (4401855301605200636929900544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35661306874852681703838643558322261 : Int) * 4401855301605200636929900544 + (2357410194337981158107265625 : Int) * 5634374786054656815270272696320000) * (5634374786054656815270272696320000 : Int) = (38678791923605297586215943558322261 : Int) * 5634374786054656815270272696320000 * 4401855301605200636929900544 := rfl
  have hBridge77 : ((q11EdgeS003G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F04AtanValue.hi)) = N3.frac (38678791923605297586215943558322261) (5634374786054656815270272696320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5634374786054656815270272696320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7547914911743 : Int) * 5634374786054656815270272696320000 ≤ (38678791921497289199981994032414601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3963752438753255134780612333797376 rfl
  have hInt80 : (38678791921497289199981994032414601 : Int) * 1099511627776 < ((7547914911743 : Int)+1) * 5634374786054656815270272696320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1670622347301401680489660362522623 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F04AtanValue.lo))) = N3.frac (7547914911743) 1099511627776 := root129_rdn_cert (7547914911743 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5634374786054656815270272696320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7547914912156 : Int)-1) * 5634374786054656815270272696320000 < (38678791923605297586215943558322261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381072697783400827582991917121535 rfl
  have hInt84 : (38678791923605297586215943558322261 : Int) * 1099511627776 ≤ (7547914912156 : Int) * 5634374786054656815270272696320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5253302088271255987687280779198464 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F04AtanValue.hi))) = N3.frac (7547914912156) 1099511627776 := root129_rup_cert (7547914912156 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082F04.g.lo = N3.frac (7547914911743) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7547914911743 : Int) * 1099511627776 = (7547914911743 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F04AtanValue.lo))) = q11EdgeS003G025082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082F04.g.hi = N3.frac (1886978728039) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7547914912156 : Int) * 274877906944 = (1886978728039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F04AtanValue.hi))) = q11EdgeS003G025082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082F04.l.lo = N3.frac (2116277783517) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2116277783517 : Int) * 1099511627776 = (2116277783517 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.lo) = q11EdgeS003G025082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082F04.l.hi = N3.frac (2116277783577) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2116277783577 : Int) * 1099511627776 = (2116277783577 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F04LogValue.hi) = q11EdgeS003G025082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082F04.a.lo = N3.frac (208816636915) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (208816636915 : Int) * 137438953472 = (208816636915 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G025082F04AtanValue.lo = q11EdgeS003G025082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082F04.a.hi = N3.frac (835266547661) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (835266547661 : Int) * 549755813888 = (835266547661 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G025082F04AtanValue.hi = q11EdgeS003G025082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082F04_exact : edge (q11EdgeS003G025082X + frequencyEdge 4) q11EdgeS003G025082Y = q11EdgeS003G025082F04 := by
  rw [q11EdgeS003G025082F04U_exact]
  exact q11EdgeS003G025082F04AtU_exact

end Li2Lean.P0.Q11Data
end
