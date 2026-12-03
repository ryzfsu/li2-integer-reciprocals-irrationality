/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G012.Coordinates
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
def q11EdgeS003G012082F01U : Rat := ((19617342674640215324221 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082F01LogArgument : Rat := ((386497955217759721395411113875275400149256841 : Rat) / 25636259176358429956649613388488696025000000)
def q11EdgeS003G012082F01AtanArgument : Rat := ((19617342674640215324221 : Rat) / 1287564213350000000000)
theorem q11EdgeS003G012082F01U_exact : q11EdgeS003G012082X + frequencyEdge 1 = q11EdgeS003G012082F01U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 2 + (3 : Int) * 5063226162868732645000) * (5063226162868732645000 : Int) = (19617342674640215324221 : Int) * 5063226162868732645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G012082X + frequencyEdge 1) = N3.frac (19617342674640215324221) (5063226162868732645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082F01U = N3.frac (19617342674640215324221) (5063226162868732645000) := rfl
  have hInt9 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19617342674640215324221 : Int) * 5063226162868732645000 = (19617342674640215324221 : Int) * 5063226162868732645000 := rfl
  have hBridge12 : (q11EdgeS003G012082X + frequencyEdge 1) = q11EdgeS003G012082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082F01LogArgument_exact : q11EdgeS003G012082F01U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082F01LogArgument := by
  have hBridge1 : q11EdgeS003G012082F01U = N3.frac (19617342674640215324221) (5063226162868732645000) := rfl
  have hInt2 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19617342674640215324221 : Int) * (19617342674640215324221 : Int) * (25636259176358429956649613388488696025000000 : Int) = (384840133614260117077188613875275400149256841 : Int) * 5063226162868732645000 * 5063226162868732645000 := rfl
  have hBridge6 : (q11EdgeS003G012082F01U * q11EdgeS003G012082F01U) = N3.frac (384840133614260117077188613875275400149256841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01U ^ 2) = (q11EdgeS003G012082F01U * q11EdgeS003G012082F01U) := pow_two q11EdgeS003G012082F01U
  have hBridge8 : (q11EdgeS003G012082F01U ^ 2) = N3.frac (384840133614260117077188613875275400149256841) (25636259176358429956649613388488696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257512842670000000 : Int) * (257512842670000000 : Int) * (1025450367054337198265984535539547841 : Int) = (66312864139984172728900000000000000 : Int) * 1012645232573746529 * 1012645232573746529 := rfl
  have hBridge14 : (q11EdgeS003G012082Y * q11EdgeS003G012082Y) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G012082Y ^ 2) = (q11EdgeS003G012082Y * q11EdgeS003G012082Y) := pow_two q11EdgeS003G012082Y
  have hBridge16 : (q11EdgeS003G012082Y ^ 2) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := hBridge15.trans hBridge14
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((384840133614260117077188613875275400149256841 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 25636259176358429956649613388488696025000000) * (25636259176358429956649613388488696025000000 : Int) = (386497955217759721395411113875275400149256841 : Int) * 25636259176358429956649613388488696025000000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082F01U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (386497955217759721395411113875275400149256841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082F01LogArgument = N3.frac (386497955217759721395411113875275400149256841) (25636259176358429956649613388488696025000000) := rfl
  have hInt23 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (386497955217759721395411113875275400149256841 : Int) * 25636259176358429956649613388488696025000000 = (386497955217759721395411113875275400149256841 : Int) * 25636259176358429956649613388488696025000000 := rfl
  have hBridge26 : ((q11EdgeS003G012082F01U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082F01AtanArgument_exact : q11EdgeS003G012082F01U / q11EdgeS003G012082Y = q11EdgeS003G012082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G012082F01U = N3.frac (19617342674640215324221) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19617342674640215324221 : Int) * 1012645232573746529 * (1287564213350000000000 : Int) = (19617342674640215324221 : Int) * 5063226162868732645000 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082F01U / q11EdgeS003G012082Y) = N3.frac (19617342674640215324221) (1287564213350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082F01AtanArgument = N3.frac (19617342674640215324221) (1287564213350000000000) := rfl
  have hInt10 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19617342674640215324221 : Int) * 1287564213350000000000 = (19617342674640215324221 : Int) * 1287564213350000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082F01U / q11EdgeS003G012082Y) = q11EdgeS003G012082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082F01LogK : Int := 4
def q11EdgeS003G012082F01LogDown : Rat := ((1036030142283 : Rat) / 1099511627776)
def q11EdgeS003G012082F01LogUp : Rat := ((259007535571 : Rat) / 274877906944)
def q11EdgeS003G012082F01LogY : Rat := ((-63481485493 : Rat) / 2135541770059)
theorem q11EdgeS003G012082F01LogK_exact : logRed q11EdgeS003G012082F01LogArgument = q11EdgeS003G012082F01LogK := by
  have hBridge1 : q11EdgeS003G012082F01LogArgument = N3.frac (386497955217759721395411113875275400149256841) (25636259176358429956649613388488696025000000) := rfl
  have hInt2 : (25636259176358429956649613388488696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1117008399388119073657113963224544525015239 : Int) * 386497955217759721395411113875275400149256841 + (16840267503719929421294504321785010583364322 : Int) * 25636259176358429956649613388488696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082F01LogArgument.num = (386497955217759721395411113875275400149256841 : Int) ∧ q11EdgeS003G012082F01LogArgument.den = (25636259176358429956649613388488696025000000 : Nat) := N3.canonical hInt2 (-1117008399388119073657113963224544525015239) (16840267503719929421294504321785010583364322) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 386497955217759721395411113875275400149256841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (386497955217759721395411113875275400149256841 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 386497955217759721395411113875275400149256841 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25636259176358429956649613388488696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25636259176358429956649613388488696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25636259176358429956649613388488696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (410180146821734879306393814215819136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (386497955217759721395411113875275400149256841 : Int) * 1 * (410180146821734879306393814215819136400000000 : Int) = (386497955217759721395411113875275400149256841 : Int) * 25636259176358429956649613388488696025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082F01LogArgument / pow2z (4 : Int)) = N3.frac (386497955217759721395411113875275400149256841) (410180146821734879306393814215819136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (410180146821734879306393814215819136400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410180146821734879306393814215819136399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (386497955217759721395411113875275400149256841 : Int) * 3 ≤ (4 : Int) * 410180146821734879306393814215819136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481226721633660353039341915237450345152229477 rfl
  have hBridge42 : (q11EdgeS003G012082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (410180146821734879306393814215819136400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410180146821734879306393814215819136399999999 rfl
  have hInt45 : (2 : Int) * 410180146821734879306393814215819136400000000 ≤ (386497955217759721395411113875275400149256841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339133572009809405573445713194187927647770523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G012082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G012082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 386497955217759721395411113875275400149256841 : Int) - (Nat.log2 25636259176358429956649613388488696025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G012082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G012082F01LogDown_exact : rdn (q11EdgeS003G012082F01LogArgument / pow2z q11EdgeS003G012082F01LogK) = q11EdgeS003G012082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G012082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G012082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F01LogArgument = N3.frac (386497955217759721395411113875275400149256841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410180146821734879306393814215819136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (386497955217759721395411113875275400149256841 : Int) * 1 * (410180146821734879306393814215819136400000000 : Int) = (386497955217759721395411113875275400149256841 : Int) * 25636259176358429956649613388488696025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F01LogArgument / pow2z q11EdgeS003G012082F01LogK) = N3.frac (386497955217759721395411113875275400149256841) (410180146821734879306393814215819136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (410180146821734879306393814215819136400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1036030142283 : Int) * 410180146821734879306393814215819136400000000 ≤ (386497955217759721395411113875275400149256841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190726570809712260079186704512958203413615616 rfl
  have hInt18 : (386497955217759721395411113875275400149256841 : Int) * 1099511627776 < ((1036030142283 : Int)+1) * 410180146821734879306393814215819136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219453576012022619227207109702860932986384383 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082F01LogArgument / pow2z q11EdgeS003G012082F01LogK)) = N3.frac (1036030142283) 1099511627776 := root129_rdn_cert (1036030142283 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082F01LogDown = N3.frac (1036030142283) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1036030142283 : Int) * 1099511627776 = (1036030142283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082F01LogArgument / pow2z q11EdgeS003G012082F01LogK)) = q11EdgeS003G012082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082F01LogUp_exact : rup (q11EdgeS003G012082F01LogArgument / pow2z q11EdgeS003G012082F01LogK) = q11EdgeS003G012082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G012082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G012082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F01LogArgument = N3.frac (386497955217759721395411113875275400149256841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410180146821734879306393814215819136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (386497955217759721395411113875275400149256841 : Int) * 1 * (410180146821734879306393814215819136400000000 : Int) = (386497955217759721395411113875275400149256841 : Int) * 25636259176358429956649613388488696025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F01LogArgument / pow2z q11EdgeS003G012082F01LogK) = N3.frac (386497955217759721395411113875275400149256841) (410180146821734879306393814215819136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (410180146821734879306393814215819136400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1036030142284 : Int)-1) * 410180146821734879306393814215819136400000000 < (386497955217759721395411113875275400149256841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190726570809712260079186704512958203413615615 rfl
  have hInt18 : (386497955217759721395411113875275400149256841 : Int) * 1099511627776 ≤ (1036030142284 : Int) * 410180146821734879306393814215819136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219453576012022619227207109702860932986384384 rfl
  have hBridge19 : (rup (q11EdgeS003G012082F01LogArgument / pow2z q11EdgeS003G012082F01LogK)) = N3.frac (1036030142284) 1099511627776 := root129_rup_cert (1036030142284 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082F01LogUp = N3.frac (259007535571) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1036030142284 : Int) * 274877906944 = (259007535571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082F01LogArgument / pow2z q11EdgeS003G012082F01LogK)) = q11EdgeS003G012082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082F01LogY_exact : logCoordinate q11EdgeS003G012082F01LogDown = q11EdgeS003G012082F01LogY := by
  have hBridge1 : q11EdgeS003G012082F01LogDown = N3.frac (1036030142283) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1036030142283 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-63481485493 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082F01LogDown - (1 : Rat)) = N3.frac (-63481485493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1036030142283 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2135541770059 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082F01LogDown + (1 : Rat)) = N3.frac (2135541770059) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-63481485493 : Int) * 1099511627776 * (2135541770059 : Int) = (-63481485493 : Int) * 1099511627776 * (2135541770059 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082F01LogDown - (1 : Rat)) / (q11EdgeS003G012082F01LogDown + (1 : Rat))) = N3.frac (-63481485493) (2135541770059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082F01LogDown = ((q11EdgeS003G012082F01LogDown - (1 : Rat)) / (q11EdgeS003G012082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082F01LogDown = N3.frac (-63481485493) (2135541770059) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt23 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-63481485493 : Int) * 2135541770059 = (-63481485493 : Int) * 2135541770059 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082F01LogDown = q11EdgeS003G012082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082F01LogH0 : Rat := ((6837729448494232110105288358927608006211168940567338922808085795477244892218529802718292285078275786178638574183106757083217548 : Rat) / 6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465)
def q11EdgeS003G012082F01LogH1 : Rat := ((499892808815506895962528085525375310145994688852602284621508128837767445733411019622226685828938251267 : Rat) / 1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265)
def q11EdgeS003G012082F01LogH2 : Rat := ((65774245501935886662461119026136649763866853941763213435887978375239296097888 : Rat) / 328663640467146931085509462914137027795472487275976458721848086490368340766065)
def q11EdgeS003G012082F01LogH3 : Rat := ((2060468934948514932205341278603824058734214213946815 : Rat) / 14413369365788893555550182151403288528389919858091173)
def q11EdgeS003G012082F01LogH4 : Rat := ((50202194259337576842575732 : Rat) / 451493326515005956057484619)
def q11EdgeS003G012082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082F01LogP1 : Rat := ((4029899000397969453049 : Rat) / 4560538651666726828863481)
def q11EdgeS003G012082F01LogP2 : Rat := ((16240085953408553401903803787560120215396401 : Rat) / 20798512793346166746825659670134615481082135437361)
def q11EdgeS003G012082F01LogP3 : Rat := ((65445906150018234070125486674278705964553656625824993774693076649 : Rat) / 94852421491240095551373582370602316824090183918030724017849375610495913641)
def q11EdgeS003G012082F01LogP4 : Rat := ((263740391774097802935783570577453779930406450912056429296434382515636884651849563752801 : Rat) / 432578134414984167873849180996525780590154867092404474132103544098572552625561739001352482754644321)
def q11EdgeS003G012082F01LogP5 : Rat := ((1062847141175005581414377956686296784340714596014026760919003986032308496917269964792635870771931469811740249 : Rat) / 1972789301865420018935944712078886431955437538819837592919835825518545036829068139004125515153574680169706524570006820941401)
def q11EdgeS003G012082F01LogP6 : Rat := ((4283166631796994512984330571697152960164869153499692125638246469882599084329537962008879733478736642456985630167139921893389069201 : Rat) / 8996981862751865951955059803911745230410812117884657910814505570112106340543937474275721625773447799096539927949384013461978537796909322359329876881)
theorem q11EdgeS003G012082F01LogH6_exact : hsum (q11EdgeS003G012082F01LogY ^ 2) 6 0 = q11EdgeS003G012082F01LogH6 := by
  have hBridge1 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt2 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge6 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge8 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082F01LogH5_exact : hsum (q11EdgeS003G012082F01LogY ^ 2) 5 1 = q11EdgeS003G012082F01LogH5 := by
  have hBridge1 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt2 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge6 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge8 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4029899000397969453049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4560538651666726828863481 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH6)) = q11EdgeS003G012082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F01LogY ^ 2) 5 0 q11EdgeS003G012082F01LogH6 q11EdgeS003G012082F01LogH5 q11EdgeS003G012082F01LogH6_exact hBridge32
theorem q11EdgeS003G012082F01LogH4_exact : hsum (q11EdgeS003G012082F01LogY ^ 2) 4 2 = q11EdgeS003G012082F01LogH4 := by
  have hBridge1 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt2 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge6 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge8 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F01LogH4 = N3.frac (50202194259337576842575732) (451493326515005956057484619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50165925168333995117498291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4029899000397969453049 : Int) * (1 : Int) * (50165925168333995117498291 : Int) = (4029899000397969453049 : Int) * 4560538651666726828863481 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH5) = N3.frac (4029899000397969453049) (50165925168333995117498291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50165925168333995117498291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (451493326515005956057484619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50165925168333995117498291 + (4029899000397969453049 : Int) * 9) * (451493326515005956057484619 : Int) = (50202194259337576842575732 : Int) * 9 * 50165925168333995117498291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH5)) = N3.frac (50202194259337576842575732) (451493326515005956057484619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (451493326515005956057484619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (451493326515005956057484619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50202194259337576842575732 : Int) * 451493326515005956057484619 = (50202194259337576842575732 : Int) * 451493326515005956057484619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH5)) = q11EdgeS003G012082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F01LogY ^ 2) 4 1 q11EdgeS003G012082F01LogH5 q11EdgeS003G012082F01LogH4 q11EdgeS003G012082F01LogH5_exact hBridge32
theorem q11EdgeS003G012082F01LogH3_exact : hsum (q11EdgeS003G012082F01LogY ^ 2) 3 3 = q11EdgeS003G012082F01LogH3 := by
  have hBridge1 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt2 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge6 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge8 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F01LogH3 = N3.frac (2060468934948514932205341278603824058734214213946815) (14413369365788893555550182151403288528389919858091173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F01LogH4 = N3.frac (50202194259337576842575732) (451493326515005956057484619) := rfl
  have hInt19 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (451493326515005956057484619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2059052766541270507935740307343326932627131408298739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4029899000397969453049 : Int) * (50202194259337576842575732 : Int) * (2059052766541270507935740307343326932627131408298739 : Int) = (202309772463489181371567322928160872440400806868 : Int) * 4560538651666726828863481 * 451493326515005956057484619 := rfl
  have hBridge23 : ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH4) = N3.frac (202309772463489181371567322928160872440400806868) (2059052766541270507935740307343326932627131408298739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2059052766541270507935740307343326932627131408298739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14413369365788893555550182151403288528389919858091173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2059052766541270507935740307343326932627131408298739 + (202309772463489181371567322928160872440400806868 : Int) * 7) * (14413369365788893555550182151403288528389919858091173 : Int) = (2060468934948514932205341278603824058734214213946815 : Int) * 7 * 2059052766541270507935740307343326932627131408298739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH4)) = N3.frac (2060468934948514932205341278603824058734214213946815) (14413369365788893555550182151403288528389919858091173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14413369365788893555550182151403288528389919858091173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14413369365788893555550182151403288528389919858091173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2060468934948514932205341278603824058734214213946815 : Int) * 14413369365788893555550182151403288528389919858091173 = (2060468934948514932205341278603824058734214213946815 : Int) * 14413369365788893555550182151403288528389919858091173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH4)) = q11EdgeS003G012082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F01LogY ^ 2) 3 2 q11EdgeS003G012082F01LogH4 q11EdgeS003G012082F01LogH3 q11EdgeS003G012082F01LogH4_exact hBridge32
theorem q11EdgeS003G012082F01LogH2_exact : hsum (q11EdgeS003G012082F01LogY ^ 2) 2 4 = q11EdgeS003G012082F01LogH2 := by
  have hBridge1 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt2 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge6 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge8 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F01LogH2 = N3.frac (65774245501935886662461119026136649763866853941763213435887978375239296097888) (328663640467146931085509462914137027795472487275976458721848086490368340766065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F01LogH3 = N3.frac (2060468934948514932205341278603824058734214213946815) (14413369365788893555550182151403288528389919858091173) := rfl
  have hInt19 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14413369365788893555550182151403288528389919858091173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65732728093429386217101892582827405559094497455195291744369617298073668153213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4029899000397969453049 : Int) * (2060468934948514932205341278603824058734214213946815 : Int) * (65732728093429386217101892582827405559094497455195291744369617298073668153213 : Int) = (8303481701300089071845288661848840954471297313584338303672215433125588935 : Int) * 4560538651666726828863481 * 14413369365788893555550182151403288528389919858091173 := rfl
  have hBridge23 : ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH3) = N3.frac (8303481701300089071845288661848840954471297313584338303672215433125588935) (65732728093429386217101892582827405559094497455195291744369617298073668153213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65732728093429386217101892582827405559094497455195291744369617298073668153213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (328663640467146931085509462914137027795472487275976458721848086490368340766065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65732728093429386217101892582827405559094497455195291744369617298073668153213 + (8303481701300089071845288661848840954471297313584338303672215433125588935 : Int) * 5) * (328663640467146931085509462914137027795472487275976458721848086490368340766065 : Int) = (65774245501935886662461119026136649763866853941763213435887978375239296097888 : Int) * 5 * 65732728093429386217101892582827405559094497455195291744369617298073668153213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH3)) = N3.frac (65774245501935886662461119026136649763866853941763213435887978375239296097888) (328663640467146931085509462914137027795472487275976458721848086490368340766065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (328663640467146931085509462914137027795472487275976458721848086490368340766065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (328663640467146931085509462914137027795472487275976458721848086490368340766065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65774245501935886662461119026136649763866853941763213435887978375239296097888 : Int) * 328663640467146931085509462914137027795472487275976458721848086490368340766065 = (65774245501935886662461119026136649763866853941763213435887978375239296097888 : Int) * 328663640467146931085509462914137027795472487275976458721848086490368340766065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH3)) = q11EdgeS003G012082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F01LogY ^ 2) 2 3 q11EdgeS003G012082F01LogH3 q11EdgeS003G012082F01LogH2 q11EdgeS003G012082F01LogH3_exact hBridge32
theorem q11EdgeS003G012082F01LogH1_exact : hsum (q11EdgeS003G012082F01LogY ^ 2) 1 5 = q11EdgeS003G012082F01LogH1 := by
  have hBridge1 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt2 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge6 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge8 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F01LogH1 = N3.frac (499892808815506895962528085525375310145994688852602284621508128837767445733411019622226685828938251267) (1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F01LogH2 = N3.frac (65774245501935886662461119026136649763866853941763213435887978375239296097888) (328663640467146931085509462914137027795472487275976458721848086490368340766065) := rfl
  have hInt19 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (328663640467146931085509462914137027795472487275976458721848086490368340766065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4029899000397969453049 : Int) * (65774245501935886662461119026136649763866853941763213435887978375239296097888 : Int) * (1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 : Int) = (265063566200182068232281474388033564365817360875116998928535403916147450887211075664568247324060512 : Int) * 4560538651666726828863481 * 328663640467146931085509462914137027795472487275976458721848086490368340766065 := rfl
  have hBridge23 : ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH2) = N3.frac (265063566200182068232281474388033564365817360875116998928535403916147450887211075664568247324060512) (1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 + (265063566200182068232281474388033564365817360875116998928535403916147450887211075664568247324060512 : Int) * 3) * (1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 : Int) = (499892808815506895962528085525375310145994688852602284621508128837767445733411019622226685828938251267 : Int) * 3 * 1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH2)) = N3.frac (499892808815506895962528085525375310145994688852602284621508128837767445733411019622226685828938251267) (1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (499892808815506895962528085525375310145994688852602284621508128837767445733411019622226685828938251267 : Int) * 1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 = (499892808815506895962528085525375310145994688852602284621508128837767445733411019622226685828938251267 : Int) * 1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH2)) = q11EdgeS003G012082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F01LogY ^ 2) 1 4 q11EdgeS003G012082F01LogH2 q11EdgeS003G012082F01LogH1 q11EdgeS003G012082F01LogH2_exact hBridge32
theorem q11EdgeS003G012082F01LogH0_exact : hsum (q11EdgeS003G012082F01LogY ^ 2) 0 6 = q11EdgeS003G012082F01LogH0 := by
  have hBridge1 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt2 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge6 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge8 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F01LogH0 = N3.frac (6837729448494232110105288358927608006211168940567338922808085795477244892218529802718292285078275786178638574183106757083217548) (6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F01LogH1 = N3.frac (499892808815506895962528085525375310145994688852602284621508128837767445733411019622226685828938251267) (1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265) := rfl
  have hInt19 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4029899000397969453049 : Int) * (499892808815506895962528085525375310145994688852602284621508128837767445733411019622226685828938251267 : Int) * (6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 : Int) = (2014517530551744492239931574266519485577868556601663340854660055486339605808701068997375071139519390605466548033122521263083 : Int) * 4560538651666726828863481 * 1498883235747920141682887412152961829744886614475181502867738780301553894847571425639686352744842572265 := rfl
  have hBridge23 : ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH1) = N3.frac (2014517530551744492239931574266519485577868556601663340854660055486339605808701068997375071139519390605466548033122521263083) (6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 + (2014517530551744492239931574266519485577868556601663340854660055486339605808701068997375071139519390605466548033122521263083 : Int) * 1) * (6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 : Int) = (6837729448494232110105288358927608006211168940567338922808085795477244892218529802718292285078275786178638574183106757083217548 : Int) * 1 * 6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH1)) = N3.frac (6837729448494232110105288358927608006211168940567338922808085795477244892218529802718292285078275786178638574183106757083217548) (6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6837729448494232110105288358927608006211168940567338922808085795477244892218529802718292285078275786178638574183106757083217548 : Int) * 6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 = (6837729448494232110105288358927608006211168940567338922808085795477244892218529802718292285078275786178638574183106757083217548 : Int) * 6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082F01LogY ^ 2) * q11EdgeS003G012082F01LogH1)) = q11EdgeS003G012082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F01LogY ^ 2) 0 5 q11EdgeS003G012082F01LogH1 q11EdgeS003G012082F01LogH0 q11EdgeS003G012082F01LogH1_exact hBridge32
theorem q11EdgeS003G012082F01LogP0_exact : (q11EdgeS003G012082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082F01LogP0 := by
  have hBridge1 : q11EdgeS003G012082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082F01LogP1_exact : (q11EdgeS003G012082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082F01LogP1 := by
  have hBridge1 : q11EdgeS003G012082F01LogP1 = N3.frac (4029899000397969453049) (4560538651666726828863481) := rfl
  have hBridge2 : q11EdgeS003G012082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt4 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge8 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge10 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4029899000397969453049 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 1 * 4560538651666726828863481 := rfl
  have hBridge15 : (q11EdgeS003G012082F01LogP0 * (q11EdgeS003G012082F01LogY ^ 2)) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4029899000397969453049 : Int) * 4560538651666726828863481 = (4029899000397969453049 : Int) * 4560538651666726828863481 := rfl
  have hBridge19 : (q11EdgeS003G012082F01LogP0 * (q11EdgeS003G012082F01LogY ^ 2)) = q11EdgeS003G012082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F01LogY ^ 2) 0 q11EdgeS003G012082F01LogP0 q11EdgeS003G012082F01LogP1 q11EdgeS003G012082F01LogP0_exact hBridge19
theorem q11EdgeS003G012082F01LogP2_exact : (q11EdgeS003G012082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082F01LogP2 := by
  have hBridge1 : q11EdgeS003G012082F01LogP2 = N3.frac (16240085953408553401903803787560120215396401) (20798512793346166746825659670134615481082135437361) := rfl
  have hBridge2 : q11EdgeS003G012082F01LogP1 = N3.frac (4029899000397969453049) (4560538651666726828863481) := rfl
  have hBridge3 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt4 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge8 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge10 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge9.trans hBridge8
  have hInt11 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20798512793346166746825659670134615481082135437361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4029899000397969453049 : Int) * (4029899000397969453049 : Int) * (20798512793346166746825659670134615481082135437361 : Int) = (16240085953408553401903803787560120215396401 : Int) * 4560538651666726828863481 * 4560538651666726828863481 := rfl
  have hBridge15 : (q11EdgeS003G012082F01LogP1 * (q11EdgeS003G012082F01LogY ^ 2)) = N3.frac (16240085953408553401903803787560120215396401) (20798512793346166746825659670134615481082135437361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20798512793346166746825659670134615481082135437361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20798512793346166746825659670134615481082135437361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16240085953408553401903803787560120215396401 : Int) * 20798512793346166746825659670134615481082135437361 = (16240085953408553401903803787560120215396401 : Int) * 20798512793346166746825659670134615481082135437361 := rfl
  have hBridge19 : (q11EdgeS003G012082F01LogP1 * (q11EdgeS003G012082F01LogY ^ 2)) = q11EdgeS003G012082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F01LogY ^ 2) 1 q11EdgeS003G012082F01LogP1 q11EdgeS003G012082F01LogP2 q11EdgeS003G012082F01LogP1_exact hBridge19
theorem q11EdgeS003G012082F01LogP3_exact : (q11EdgeS003G012082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082F01LogP3 := by
  have hBridge1 : q11EdgeS003G012082F01LogP3 = N3.frac (65445906150018234070125486674278705964553656625824993774693076649) (94852421491240095551373582370602316824090183918030724017849375610495913641) := rfl
  have hBridge2 : q11EdgeS003G012082F01LogP2 = N3.frac (16240085953408553401903803787560120215396401) (20798512793346166746825659670134615481082135437361) := rfl
  have hBridge3 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt4 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge8 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge10 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge9.trans hBridge8
  have hInt11 : (20798512793346166746825659670134615481082135437361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94852421491240095551373582370602316824090183918030724017849375610495913641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16240085953408553401903803787560120215396401 : Int) * (4029899000397969453049 : Int) * (94852421491240095551373582370602316824090183918030724017849375610495913641 : Int) = (65445906150018234070125486674278705964553656625824993774693076649 : Int) * 20798512793346166746825659670134615481082135437361 * 4560538651666726828863481 := rfl
  have hBridge15 : (q11EdgeS003G012082F01LogP2 * (q11EdgeS003G012082F01LogY ^ 2)) = N3.frac (65445906150018234070125486674278705964553656625824993774693076649) (94852421491240095551373582370602316824090183918030724017849375610495913641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94852421491240095551373582370602316824090183918030724017849375610495913641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94852421491240095551373582370602316824090183918030724017849375610495913641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65445906150018234070125486674278705964553656625824993774693076649 : Int) * 94852421491240095551373582370602316824090183918030724017849375610495913641 = (65445906150018234070125486674278705964553656625824993774693076649 : Int) * 94852421491240095551373582370602316824090183918030724017849375610495913641 := rfl
  have hBridge19 : (q11EdgeS003G012082F01LogP2 * (q11EdgeS003G012082F01LogY ^ 2)) = q11EdgeS003G012082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F01LogY ^ 2) 2 q11EdgeS003G012082F01LogP2 q11EdgeS003G012082F01LogP3 q11EdgeS003G012082F01LogP2_exact hBridge19
theorem q11EdgeS003G012082F01LogP4_exact : (q11EdgeS003G012082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082F01LogP4 := by
  have hBridge1 : q11EdgeS003G012082F01LogP4 = N3.frac (263740391774097802935783570577453779930406450912056429296434382515636884651849563752801) (432578134414984167873849180996525780590154867092404474132103544098572552625561739001352482754644321) := rfl
  have hBridge2 : q11EdgeS003G012082F01LogP3 = N3.frac (65445906150018234070125486674278705964553656625824993774693076649) (94852421491240095551373582370602316824090183918030724017849375610495913641) := rfl
  have hBridge3 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt4 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge8 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge10 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge9.trans hBridge8
  have hInt11 : (94852421491240095551373582370602316824090183918030724017849375610495913641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432578134414984167873849180996525780590154867092404474132103544098572552625561739001352482754644321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65445906150018234070125486674278705964553656625824993774693076649 : Int) * (4029899000397969453049 : Int) * (432578134414984167873849180996525780590154867092404474132103544098572552625561739001352482754644321 : Int) = (263740391774097802935783570577453779930406450912056429296434382515636884651849563752801 : Int) * 94852421491240095551373582370602316824090183918030724017849375610495913641 * 4560538651666726828863481 := rfl
  have hBridge15 : (q11EdgeS003G012082F01LogP3 * (q11EdgeS003G012082F01LogY ^ 2)) = N3.frac (263740391774097802935783570577453779930406450912056429296434382515636884651849563752801) (432578134414984167873849180996525780590154867092404474132103544098572552625561739001352482754644321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432578134414984167873849180996525780590154867092404474132103544098572552625561739001352482754644321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432578134414984167873849180996525780590154867092404474132103544098572552625561739001352482754644321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263740391774097802935783570577453779930406450912056429296434382515636884651849563752801 : Int) * 432578134414984167873849180996525780590154867092404474132103544098572552625561739001352482754644321 = (263740391774097802935783570577453779930406450912056429296434382515636884651849563752801 : Int) * 432578134414984167873849180996525780590154867092404474132103544098572552625561739001352482754644321 := rfl
  have hBridge19 : (q11EdgeS003G012082F01LogP3 * (q11EdgeS003G012082F01LogY ^ 2)) = q11EdgeS003G012082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F01LogY ^ 2) 3 q11EdgeS003G012082F01LogP3 q11EdgeS003G012082F01LogP4 q11EdgeS003G012082F01LogP3_exact hBridge19
theorem q11EdgeS003G012082F01LogP5_exact : (q11EdgeS003G012082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082F01LogP5 := by
  have hBridge1 : q11EdgeS003G012082F01LogP5 = N3.frac (1062847141175005581414377956686296784340714596014026760919003986032308496917269964792635870771931469811740249) (1972789301865420018935944712078886431955437538819837592919835825518545036829068139004125515153574680169706524570006820941401) := rfl
  have hBridge2 : q11EdgeS003G012082F01LogP4 = N3.frac (263740391774097802935783570577453779930406450912056429296434382515636884651849563752801) (432578134414984167873849180996525780590154867092404474132103544098572552625561739001352482754644321) := rfl
  have hBridge3 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt4 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge8 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge10 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge9.trans hBridge8
  have hInt11 : (432578134414984167873849180996525780590154867092404474132103544098572552625561739001352482754644321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1972789301865420018935944712078886431955437538819837592919835825518545036829068139004125515153574680169706524570006820941401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263740391774097802935783570577453779930406450912056429296434382515636884651849563752801 : Int) * (4029899000397969453049 : Int) * (1972789301865420018935944712078886431955437538819837592919835825518545036829068139004125515153574680169706524570006820941401 : Int) = (1062847141175005581414377956686296784340714596014026760919003986032308496917269964792635870771931469811740249 : Int) * 432578134414984167873849180996525780590154867092404474132103544098572552625561739001352482754644321 * 4560538651666726828863481 := rfl
  have hBridge15 : (q11EdgeS003G012082F01LogP4 * (q11EdgeS003G012082F01LogY ^ 2)) = N3.frac (1062847141175005581414377956686296784340714596014026760919003986032308496917269964792635870771931469811740249) (1972789301865420018935944712078886431955437538819837592919835825518545036829068139004125515153574680169706524570006820941401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1972789301865420018935944712078886431955437538819837592919835825518545036829068139004125515153574680169706524570006820941401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1972789301865420018935944712078886431955437538819837592919835825518545036829068139004125515153574680169706524570006820941401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1062847141175005581414377956686296784340714596014026760919003986032308496917269964792635870771931469811740249 : Int) * 1972789301865420018935944712078886431955437538819837592919835825518545036829068139004125515153574680169706524570006820941401 = (1062847141175005581414377956686296784340714596014026760919003986032308496917269964792635870771931469811740249 : Int) * 1972789301865420018935944712078886431955437538819837592919835825518545036829068139004125515153574680169706524570006820941401 := rfl
  have hBridge19 : (q11EdgeS003G012082F01LogP4 * (q11EdgeS003G012082F01LogY ^ 2)) = q11EdgeS003G012082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F01LogY ^ 2) 4 q11EdgeS003G012082F01LogP4 q11EdgeS003G012082F01LogP5 q11EdgeS003G012082F01LogP4_exact hBridge19
theorem q11EdgeS003G012082F01LogP6_exact : (q11EdgeS003G012082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082F01LogP6 := by
  have hBridge1 : q11EdgeS003G012082F01LogP6 = N3.frac (4283166631796994512984330571697152960164869153499692125638246469882599084329537962008879733478736642456985630167139921893389069201) (8996981862751865951955059803911745230410812117884657910814505570112106340543937474275721625773447799096539927949384013461978537796909322359329876881) := rfl
  have hBridge2 : q11EdgeS003G012082F01LogP5 = N3.frac (1062847141175005581414377956686296784340714596014026760919003986032308496917269964792635870771931469811740249) (1972789301865420018935944712078886431955437538819837592919835825518545036829068139004125515153574680169706524570006820941401) := rfl
  have hBridge3 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hInt4 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge8 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge10 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge9.trans hBridge8
  have hInt11 : (1972789301865420018935944712078886431955437538819837592919835825518545036829068139004125515153574680169706524570006820941401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8996981862751865951955059803911745230410812117884657910814505570112106340543937474275721625773447799096539927949384013461978537796909322359329876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1062847141175005581414377956686296784340714596014026760919003986032308496917269964792635870771931469811740249 : Int) * (4029899000397969453049 : Int) * (8996981862751865951955059803911745230410812117884657910814505570112106340543937474275721625773447799096539927949384013461978537796909322359329876881 : Int) = (4283166631796994512984330571697152960164869153499692125638246469882599084329537962008879733478736642456985630167139921893389069201 : Int) * 1972789301865420018935944712078886431955437538819837592919835825518545036829068139004125515153574680169706524570006820941401 * 4560538651666726828863481 := rfl
  have hBridge15 : (q11EdgeS003G012082F01LogP5 * (q11EdgeS003G012082F01LogY ^ 2)) = N3.frac (4283166631796994512984330571697152960164869153499692125638246469882599084329537962008879733478736642456985630167139921893389069201) (8996981862751865951955059803911745230410812117884657910814505570112106340543937474275721625773447799096539927949384013461978537796909322359329876881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8996981862751865951955059803911745230410812117884657910814505570112106340543937474275721625773447799096539927949384013461978537796909322359329876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8996981862751865951955059803911745230410812117884657910814505570112106340543937474275721625773447799096539927949384013461978537796909322359329876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4283166631796994512984330571697152960164869153499692125638246469882599084329537962008879733478736642456985630167139921893389069201 : Int) * 8996981862751865951955059803911745230410812117884657910814505570112106340543937474275721625773447799096539927949384013461978537796909322359329876881 = (4283166631796994512984330571697152960164869153499692125638246469882599084329537962008879733478736642456985630167139921893389069201 : Int) * 8996981862751865951955059803911745230410812117884657910814505570112106340543937474275721625773447799096539927949384013461978537796909322359329876881 := rfl
  have hBridge19 : (q11EdgeS003G012082F01LogP5 * (q11EdgeS003G012082F01LogY ^ 2)) = q11EdgeS003G012082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F01LogY ^ 2) 5 q11EdgeS003G012082F01LogP5 q11EdgeS003G012082F01LogP6 q11EdgeS003G012082F01LogP5_exact hBridge19
def q11EdgeS003G012082F01LogPositive : QI := ⟨((186444107973 : Rat) / 68719476736), ((1491552863785 : Rat) / 549755813888)⟩
theorem q11EdgeS003G012082F01LogPositive_exact : logPos q11EdgeS003G012082F01LogArgument q11EdgeS003G012082F01LogK = q11EdgeS003G012082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082F01LogArgument q11EdgeS003G012082F01LogK q11EdgeS003G012082F01LogDown q11EdgeS003G012082F01LogUp q11EdgeS003G012082F01LogY q11EdgeS003G012082F01LogH0 q11EdgeS003G012082F01LogP6 q11EdgeS003G012082F01LogPositive
    q11EdgeS003G012082F01LogDown_exact q11EdgeS003G012082F01LogUp_exact q11EdgeS003G012082F01LogY_exact q11EdgeS003G012082F01LogH0_exact q11EdgeS003G012082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F01LogDown = N3.frac (1036030142283) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082F01LogUp = N3.frac (259007535571) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G012082F01LogY = N3.frac (-63481485493) (2135541770059) := rfl
  have hBridge7 : q11EdgeS003G012082F01LogH0 = N3.frac (6837729448494232110105288358927608006211168940567338922808085795477244892218529802718292285078275786178638574183106757083217548) (6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465) := rfl
  have hBridge8 : q11EdgeS003G012082F01LogP6 = N3.frac (4283166631796994512984330571697152960164869153499692125638246469882599084329537962008879733478736642456985630167139921893389069201) (8996981862751865951955059803911745230410812117884657910814505570112106340543937474275721625773447799096539927949384013461978537796909322359329876881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1036030142283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1036030142282 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2135541770059 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2135541770058 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-63481485493 : Int) * 1 < (0 : Int) * 2135541770059 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63481485492 rfl
  have hBridge16 : q11EdgeS003G012082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G012082F01LogY) = N3.frac (63481485493) (2135541770059) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-63481485493) (2135541770059))
  have hInt18 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-63481485493 : Int) * (6837729448494232110105288358927608006211168940567338922808085795477244892218529802718292285078275786178638574183106757083217548 : Int) * (14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435 : Int) = (-434069222789645486391823641659844724683484974995197705017855745248688086636978948257049423660930384689752414553495095925448549767125031164 : Int) * 2135541770059 * 6835714930963680365613048427353341486725591072010737259467231135421758552612721101649294910007136266788033107635073634561954465 := rfl
  have hBridge22 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogH0) = N3.frac (-434069222789645486391823641659844724683484974995197705017855745248688086636978948257049423660930384689752414553495095925448549767125031164) (14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-434069222789645486391823641659844724683484974995197705017855745248688086636978948257049423660930384689752414553495095925448549767125031164 : Int) * (14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435 : Int) = (-868138445579290972783647283319689449366969949990395410035711490497376173273957896514098847321860769379504829106990191850897099534250062328 : Int) * 1 * 14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogH0)) = N3.frac (-868138445579290972783647283319689449366969949990395410035711490497376173273957896514098847321860769379504829106990191850897099534250062328) (14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8996981862751865951955059803911745230410812117884657910814505570112106340543937474275721625773447799096539927949384013461978537796909322359329876881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19213430572369838815743203465266889861571356505959088925660506183610122501550037270676196339713773907805862698755395862267311131103080368530761551307533282105979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63481485493 : Int) * (4283166631796994512984330571697152960164869153499692125638246469882599084329537962008879733478736642456985630167139921893389069201 : Int) * (19213430572369838815743203465266889861571356505959088925660506183610122501550037270676196339713773907805862698755395862267311131103080368530761551307533282105979 : Int) = (271901780400522579697015381323509212030108148056133895853670676643810675185000647766659483938012126592100661157964756116976331289088054601093 : Int) * 2135541770059 * 8996981862751865951955059803911745230410812117884657910814505570112106340543937474275721625773447799096539927949384013461978537796909322359329876881 := rfl
  have hBridge32 : ((-q11EdgeS003G012082F01LogY) * q11EdgeS003G012082F01LogP6) = N3.frac (271901780400522579697015381323509212030108148056133895853670676643810675185000647766659483938012126592100661157964756116976331289088054601093) (19213430572369838815743203465266889861571356505959088925660506183610122501550037270676196339713773907805862698755395862267311131103080368530761551307533282105979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2135541770059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-63481485493 : Int) * (-63481485493 : Int) * (4560538651666726828863481 : Int) = (4029899000397969453049 : Int) * 2135541770059 * 2135541770059 := rfl
  have hBridge37 : (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) = N3.frac (4029899000397969453049) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G012082F01LogY ^ 2) = (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogY) := pow_two q11EdgeS003G012082F01LogY
  have hBridge39 : (q11EdgeS003G012082F01LogY ^ 2) = N3.frac (4029899000397969453049) (4560538651666726828863481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4560538651666726828863481 - (4029899000397969453049 : Int) * 1) * (4560538651666726828863481 : Int) = (4556508752666328859410432 : Int) * 1 * 4560538651666726828863481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G012082F01LogY ^ 2)) = N3.frac (4556508752666328859410432) (4560538651666726828863481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19213430572369838815743203465266889861571356505959088925660506183610122501550037270676196339713773907805862698755395862267311131103080368530761551307533282105979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4560538651666726828863481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19196452712829165578484992797802683141946158096786704447192031535337387230825085273603887290845810570768558881300167265971541962940177718206436732543234566258688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4556508752666328859410432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (271901780400522579697015381323509212030108148056133895853670676643810675185000647766659483938012126592100661157964756116976331289088054601093 : Int) * 4560538651666726828863481 * (19196452712829165578484992797802683141946158096786704447192031535337387230825085273603887290845810570768558881300167265971541962940177718206436732543234566258688 : Int) = (271901780400522579697015381323509212030108148056133895853670676643810675185000647766659483938012126592100661157964756116976331289088054601093 : Int) * 19213430572369838815743203465266889861571356505959088925660506183610122501550037270676196339713773907805862698755395862267311131103080368530761551307533282105979 * (4556508752666328859410432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G012082F01LogY) * q11EdgeS003G012082F01LogP6) / ((1 : Rat) - (q11EdgeS003G012082F01LogY ^ 2))) = N3.frac (271901780400522579697015381323509212030108148056133895853670676643810675185000647766659483938012126592100661157964756116976331289088054601093) (19196452712829165578484992797802683141946158096786704447192031535337387230825085273603887290845810570768558881300167265971541962940177718206436732543234566258688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19196452712829165578484992797802683141946158096786704447192031535337387230825085273603887290845810570768558881300167265971541962940177718206436732543234566258688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9598226356414582789242496398901341570973079048393352223596015767668693615412542636801943645422905285384279440650083632985770981470088859103218366271617283129344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (271901780400522579697015381323509212030108148056133895853670676643810675185000647766659483938012126592100661157964756116976331289088054601093 : Int) * (9598226356414582789242496398901341570973079048393352223596015767668693615412542636801943645422905285384279440650083632985770981470088859103218366271617283129344 : Int) = (271901780400522579697015381323509212030108148056133895853670676643810675185000647766659483938012126592100661157964756116976331289088054601093 : Int) * 1 * 19196452712829165578484992797802683141946158096786704447192031535337387230825085273603887290845810570768558881300167265971541962940177718206436732543234566258688 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G012082F01LogY) * q11EdgeS003G012082F01LogP6) / ((1 : Rat) - (q11EdgeS003G012082F01LogY ^ 2)))) = N3.frac (271901780400522579697015381323509212030108148056133895853670676643810675185000647766659483938012126592100661157964756116976331289088054601093) (9598226356414582789242496398901341570973079048393352223596015767668693615412542636801943645422905285384279440650083632985770981470088859103218366271617283129344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G012082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G012082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G012082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G012082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((259007535571 : Int) * 1099511627776 - (1036030142283 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G012082F01LogUp - q11EdgeS003G012082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1036030142283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1036030142283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1036030142283 : Int) = (1 : Int) * 1099511627776 * (1036030142283 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G012082F01LogUp - q11EdgeS003G012082F01LogDown) / q11EdgeS003G012082F01LogDown) = N3.frac (1) (1036030142283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9598226356414582789242496398901341570973079048393352223596015767668693615412542636801943645422905285384279440650083632985770981470088859103218366271617283129344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-868138445579290972783647283319689449366969949990395410035711490497376173273957896514098847321860769379504829106990191850897099534250062328 : Int) * 9598226356414582789242496398901341570973079048393352223596015767668693615412542636801943645422905285384279440650083632985770981470088859103218366271617283129344 - (271901780400522579697015381323509212030108148056133895853670676643810675185000647766659483938012126592100661157964756116976331289088054601093 : Int) * 14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435) * (11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320 : Int) = (-659280070968030121596792722253789561326228725707109330047328158344943003412179764131141904232446915892897149544033790148641497397360142254256190716186110619830031 : Int) * 14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435 * 9598226356414582789242496398901341570973079048393352223596015767668693615412542636801943645422905285384279440650083632985770981470088859103218366271617283129344 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082F01LogY) * q11EdgeS003G012082F01LogP6) / ((1 : Rat) - (q11EdgeS003G012082F01LogY ^ 2))))) = N3.frac (-659280070968030121596792722253789561326228725707109330047328158344943003412179764131141904232446915892897149544033790148641497397360142254256190716186110619830031) (11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G012082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1057238716283687889249332746575455619285002355660850698304500409284338104801319765616058817907662926160702014346203479394775913581652892328664513878223224832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-659280070968030121596792722253789561326228725707109330047328158344943003412179764131141904232446915892897149544033790148641497397360142254256190716186110619830031 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320) * (1057238716283687889249332746575455619285002355660850698304500409284338104801319765616058817907662926160702014346203479394775913581652892328664513878223224832000000000000000000000 : Int) = (2868414294383346790910517170255234111286014447778164824466674953682467070363031451983901395359078848693375645362013034580472751279231857302492886944031722673693737358050216762401 : Int) * 11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082F01LogY) * q11EdgeS003G012082F01LogP6) / ((1 : Rat) - (q11EdgeS003G012082F01LogY ^ 2))))) + ((q11EdgeS003G012082F01LogK : Rat) * L2.lo)) = N3.frac (2868414294383346790910517170255234111286014447778164824466674953682467070363031451983901395359078848693375645362013034580472751279231857302492886944031722673693737358050216762401) (1057238716283687889249332746575455619285002355660850698304500409284338104801319765616058817907662926160702014346203479394775913581652892328664513878223224832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9598226356414582789242496398901341570973079048393352223596015767668693615412542636801943645422905285384279440650083632985770981470088859103218366271617283129344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-868138445579290972783647283319689449366969949990395410035711490497376173273957896514098847321860769379504829106990191850897099534250062328 : Int) * 9598226356414582789242496398901341570973079048393352223596015767668693615412542636801943645422905285384279440650083632985770981470088859103218366271617283129344 + (271901780400522579697015381323509212030108148056133895853670676643810675185000647766659483938012126592100661157964756116976331289088054601093 : Int) * 14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435) * (11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320 : Int) = (-659280070968030120968699609528582402226123194849803050257778336335273703990200501083939244555095419551913741647225777720888970122461555624040865438392704491305201 : Int) * 14597954763288912954622393715217041151190247409934817179336233534246258592949092300536635716365938895498129477238099616983238757284658363435 * 9598226356414582789242496398901341570973079048393352223596015767668693615412542636801943645422905285384279440650083632985770981470088859103218366271617283129344 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F01LogY) * q11EdgeS003G012082F01LogP6) / ((1 : Rat) - (q11EdgeS003G012082F01LogY ^ 2))))) = N3.frac (-659280070968030120968699609528582402226123194849803050257778336335273703990200501083939244555095419551913741647225777720888970122461555624040865438392704491305201) (11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1036030142283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-659280070968030120968699609528582402226123194849803050257778336335273703990200501083939244555095419551913741647225777720888970122461555624040865438392704491305201 : Int) * 1036030142283 + (1 : Int) * 11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320) * (11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320 : Int) = (-659280070957329706966043472561842107734629967451616673024742603808001069960563180266091721973985616262030906101711311120968122888732166970353861375077725125458161 : Int) * 11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320 * 1036030142283 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F01LogY) * q11EdgeS003G012082F01LogP6) / ((1 : Rat) - (q11EdgeS003G012082F01LogY ^ 2))))) + ((q11EdgeS003G012082F01LogUp - q11EdgeS003G012082F01LogDown) / q11EdgeS003G012082F01LogDown)) = N3.frac (-659280070957329706966043472561842107734629967451616673024742603808001069960563180266091721973985616262030906101711311120968122888732166970353861375077725125458161) (11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G012082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1057238716283687889249332746575455619285002355660850698304500409284338104801319765616058817907662926160702014346203479394775913581652892328664513878223224832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-659280070957329706966043472561842107734629967451616673024742603808001069960563180266091721973985616262030906101711311120968122888732166970353861375077725125458161 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320) * (1057238716283687889249332746575455619285002355660850698304500409284338104801319765616058817907662926160702014346203479394775913581652892328664513878223224832000000000000000000000 : Int) = (2868414294384367261975570447791491170962938112979200977790848039824102890820931516138686508384903132923883612651382264988773985097708664102219048068785693394311865071461058880479 : Int) * 11085951441658843121575083340731049514473906300894321818253398211657341125801486745506244910463455604618842753950846596098565483597952632264217213043717962014392320 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F01LogY) * q11EdgeS003G012082F01LogP6) / ((1 : Rat) - (q11EdgeS003G012082F01LogY ^ 2))))) + ((q11EdgeS003G012082F01LogUp - q11EdgeS003G012082F01LogDown) / q11EdgeS003G012082F01LogDown)) + ((q11EdgeS003G012082F01LogK : Rat) * L2.hi)) = N3.frac (2868414294384367261975570447791491170962938112979200977790848039824102890820931516138686508384903132923883612651382264988773985097708664102219048068785693394311865071461058880479) (1057238716283687889249332746575455619285002355660850698304500409284338104801319765616058817907662926160702014346203479394775913581652892328664513878223224832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1057238716283687889249332746575455619285002355660850698304500409284338104801319765616058817907662926160702014346203479394775913581652892328664513878223224832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2983105727568 : Int) * 1057238716283687889249332746575455619285002355660850698304500409284338104801319765616058817907662926160702014346203479394775913581652892328664513878223224832000000000000000000000 ≤ (2868414294383346790910517170255234111286014447778164824466674953682467070363031451983901395359078848693375645362013034580472751279231857302492886944031722673693737358050216762401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 870994271367686693827491505765514045767826879911531942789569655727405529991838019217676159664623144346952209178874039322861579447386092013731141555803488470815569977164144050176 rfl
  have hInt115 : (2868414294383346790910517170255234111286014447778164824466674953682467070363031451983901395359078848693375645362013034580472751279231857302492886944031722673693737358050216762401 : Int) * 1099511627776 < ((2983105727568 : Int)+1) * 1057238716283687889249332746575455619285002355660850698304500409284338104801319765616058817907662926160702014346203479394775913581652892328664513878223224832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186244444916001195421841240809941573517175475749318755514930753556932574809481746398382658243039781813749805167329440071914334134266800314933372322419736361184430022835855949823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082F01LogY) * q11EdgeS003G012082F01LogP6) / ((1 : Rat) - (q11EdgeS003G012082F01LogY ^ 2))))) + ((q11EdgeS003G012082F01LogK : Rat) * L2.lo))) = N3.frac (2983105727568) 1099511627776 := root129_rdn_cert (2983105727568 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1057238716283687889249332746575455619285002355660850698304500409284338104801319765616058817907662926160702014346203479394775913581652892328664513878223224832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2983105727570 : Int)-1) * 1057238716283687889249332746575455619285002355660850698304500409284338104801319765616058817907662926160702014346203479394775913581652892328664513878223224832000000000000000000000 < (2868414294384367261975570447791491170962938112979200977790848039824102890820931516138686508384903132923883612651382264988773985097708664102219048068785693394311865071461058880479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935775356919036376632053302935970215770131747537744597244537485498048642753127496117816820192862931857575141352357258630699615135309849014955982223861590704627412272045520584703 rfl
  have hInt119 : (2868414294384367261975570447791491170962938112979200977790848039824102890820931516138686508384903132923883612651382264988773985097708664102219048068785693394311865071461058880479 : Int) * 1099511627776 ≤ (2983105727570 : Int) * 1057238716283687889249332746575455619285002355660850698304500409284338104801319765616058817907662926160702014346203479394775913581652892328664513878223224832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121463359364651512617279443639485403514870608123106101059962923786289462048192269498241997714799994303126872993846220764076298446343043313708531654361634127372587727954479415296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F01LogY) * q11EdgeS003G012082F01LogP6) / ((1 : Rat) - (q11EdgeS003G012082F01LogY ^ 2))))) + ((q11EdgeS003G012082F01LogUp - q11EdgeS003G012082F01LogDown) / q11EdgeS003G012082F01LogDown)) + ((q11EdgeS003G012082F01LogK : Rat) * L2.hi))) = N3.frac (2983105727570) 1099511627776 := root129_rup_cert (2983105727570 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G012082F01LogPositive.lo = N3.frac (186444107973) (68719476736) := rfl
  have hBridge122 : q11EdgeS003G012082F01LogPositive.hi = N3.frac (1491552863785) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2983105727568 : Int) * 68719476736 = (186444107973 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082F01LogY) * q11EdgeS003G012082F01LogP6) / ((1 : Rat) - (q11EdgeS003G012082F01LogY ^ 2))))) + ((q11EdgeS003G012082F01LogK : Rat) * L2.lo))) = q11EdgeS003G012082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2983105727570 : Int) * 549755813888 = (1491552863785 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G012082F01LogY * q11EdgeS003G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F01LogY) * q11EdgeS003G012082F01LogP6) / ((1 : Rat) - (q11EdgeS003G012082F01LogY ^ 2))))) + ((q11EdgeS003G012082F01LogUp - q11EdgeS003G012082F01LogDown) / q11EdgeS003G012082F01LogDown)) + ((q11EdgeS003G012082F01LogK : Rat) * L2.hi))) = q11EdgeS003G012082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G012082F01LogValue : QI := ⟨((186444107973 : Rat) / 68719476736), ((1491552863785 : Rat) / 549755813888)⟩
theorem q11EdgeS003G012082F01LogValue_exact : logI q11EdgeS003G012082F01LogArgument = q11EdgeS003G012082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082F01LogArgument q11EdgeS003G012082F01LogK q11EdgeS003G012082F01LogPositive q11EdgeS003G012082F01LogValue q11EdgeS003G012082F01LogK_exact q11EdgeS003G012082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F01LogArgument = N3.frac (386497955217759721395411113875275400149256841) (25636259176358429956649613388488696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt7 : (0 : Int) * 25636259176358429956649613388488696025000000 < (386497955217759721395411113875275400149256841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386497955217759721395411113875275400149256840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082F01LogPositive.lo = N3.frac (186444107973) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G012082F01LogPositive.hi = N3.frac (1491552863785) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G012082F01LogValue.lo = N3.frac (186444107973) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G012082F01LogValue.hi = N3.frac (1491552863785) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (186444107973 : Int) * 68719476736 = (186444107973 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G012082F01LogPositive.lo = q11EdgeS003G012082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1491552863785 : Int) * 549755813888 = (1491552863785 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G012082F01LogPositive.hi = q11EdgeS003G012082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082F01AtanMagnitude : Rat := ((19617342674640215324221 : Rat) / 1287564213350000000000)
def q11EdgeS003G012082F01AtanReduced : Rat := ((1287564213350000000000 : Rat) / 19617342674640215324221)
def q11EdgeS003G012082F01AtanRatio : Rat := ((1287564213350000000000 : Rat) / 19617342674640215324221)
def q11EdgeS003G012082F01AtanDown : Rat := ((72165320633 : Rat) / 1099511627776)
def q11EdgeS003G012082F01AtanUp : Rat := ((36082660317 : Rat) / 549755813888)
def q11EdgeS003G012082F01AtanIndex : Nat := 0
theorem q11EdgeS003G012082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082F01AtanArgument = q11EdgeS003G012082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082F01AtanArgument = N3.frac (19617342674640215324221) (1287564213350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (0 : Int) * 1287564213350000000000 ≤ (19617342674640215324221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19617342674640215324221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082F01AtanMagnitude = N3.frac (19617342674640215324221) (1287564213350000000000) := rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19617342674640215324221 : Int) * 1287564213350000000000 = (19617342674640215324221 : Int) * 1287564213350000000000 := rfl
  have hBridge11 : q11EdgeS003G012082F01AtanArgument = q11EdgeS003G012082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082F01AtanMagnitude = q11EdgeS003G012082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G012082F01AtanMagnitude = N3.frac (19617342674640215324221) (1287564213350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (1 : Int) * 1287564213350000000000 < (19617342674640215324221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18329778461290215324220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19617342674640215324221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19617342674640215324221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1287564213350000000000 * (19617342674640215324221 : Int) = (1287564213350000000000 : Int) * 1 * (19617342674640215324221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082F01AtanMagnitude) = N3.frac (1287564213350000000000) (19617342674640215324221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082F01AtanReduced = N3.frac (1287564213350000000000) (19617342674640215324221) := rfl
  have hInt14 : (19617342674640215324221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19617342674640215324221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1287564213350000000000 : Int) * 19617342674640215324221 = (1287564213350000000000 : Int) * 19617342674640215324221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082F01AtanMagnitude) = q11EdgeS003G012082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082F01AtanIndex_exact : atIdx q11EdgeS003G012082F01AtanReduced = q11EdgeS003G012082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G012082F01AtanReduced = N3.frac (1287564213350000000000) (19617342674640215324221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19617342674640215324221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19617342674640215324220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1287564213350000000000 : Int) * 8 < (1 : Int) * 19617342674640215324221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9316828967840215324220 rfl
  have hBridge13 : q11EdgeS003G012082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G012082F01AtanIndex]
theorem q11EdgeS003G012082F01AtanRatio_exact : (q11EdgeS003G012082F01AtanReduced - (q11EdgeS003G012082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082F01AtanReduced * ((q11EdgeS003G012082F01AtanIndex : Rat) / 4)) = q11EdgeS003G012082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G012082F01AtanReduced = N3.frac (1287564213350000000000) (19617342674640215324221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G012082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G012082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G012082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19617342674640215324221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19617342674640215324221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1287564213350000000000 : Int) * 1 - (0 : Int) * 19617342674640215324221) * (19617342674640215324221 : Int) = (1287564213350000000000 : Int) * 19617342674640215324221 * 1 := rfl
  have hBridge16 : (q11EdgeS003G012082F01AtanReduced - ((q11EdgeS003G012082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1287564213350000000000) (19617342674640215324221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19617342674640215324221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287564213350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19617342674640215324221 * 1 := rfl
  have hBridge22 : (q11EdgeS003G012082F01AtanReduced * ((q11EdgeS003G012082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082F01AtanReduced * ((q11EdgeS003G012082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19617342674640215324221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19617342674640215324221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1287564213350000000000 : Int) * 1 * (19617342674640215324221 : Int) = (1287564213350000000000 : Int) * 19617342674640215324221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082F01AtanReduced - ((q11EdgeS003G012082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082F01AtanReduced * ((q11EdgeS003G012082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1287564213350000000000) (19617342674640215324221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082F01AtanRatio = N3.frac (1287564213350000000000) (19617342674640215324221) := rfl
  have hInt35 : (19617342674640215324221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19617342674640215324221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1287564213350000000000 : Int) * 19617342674640215324221 = (1287564213350000000000 : Int) * 19617342674640215324221 := rfl
  have hBridge38 : ((q11EdgeS003G012082F01AtanReduced - ((q11EdgeS003G012082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082F01AtanReduced * ((q11EdgeS003G012082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082F01AtanDown_exact : rdn q11EdgeS003G012082F01AtanRatio = q11EdgeS003G012082F01AtanDown := by
  have hBridge1 : q11EdgeS003G012082F01AtanRatio = N3.frac (1287564213350000000000) (19617342674640215324221) := rfl
  have hInt2 : 0 < (19617342674640215324221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72165320633 : Int) * 19617342674640215324221 ≤ (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3738513221031484048107 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 < ((72165320633 : Int)+1) * 19617342674640215324221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15878829453608731276113 rfl
  have hBridge5 : (rdn q11EdgeS003G012082F01AtanRatio) = N3.frac (72165320633) 1099511627776 := root129_rdn_cert (72165320633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72165320633 : Int) * 1099511627776 = (72165320633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082F01AtanRatio) = q11EdgeS003G012082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082F01AtanUp_exact : rup q11EdgeS003G012082F01AtanRatio = q11EdgeS003G012082F01AtanUp := by
  have hBridge1 : q11EdgeS003G012082F01AtanRatio = N3.frac (1287564213350000000000) (19617342674640215324221) := rfl
  have hInt2 : 0 < (19617342674640215324221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72165320634 : Int)-1) * 19617342674640215324221 < (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3738513221031484048106 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 ≤ (72165320634 : Int) * 19617342674640215324221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15878829453608731276114 rfl
  have hBridge5 : (rup q11EdgeS003G012082F01AtanRatio) = N3.frac (72165320634) 1099511627776 := root129_rup_cert (72165320634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082F01AtanUp = N3.frac (36082660317) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72165320634 : Int) * 549755813888 = (36082660317 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082F01AtanRatio) = q11EdgeS003G012082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082F01AtanH0 : Rat := ((1276382981444684642323230023830985299610107659288170286478541811464662121532672679671873960085302926711289979157814515339299 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G012082F01AtanH1 : Rat := ((351529711464404394939234971702185500295746451115085752397556344015508751608401291546427841592964589 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G012082F01AtanH2 : Rat := ((174381431776937276565045697472471621006559364965306061482006826483055808259 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G012082F01AtanH3 : Rat := ((144205587654498643990854034055483326750409811146719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G012082F01AtanH4 : Rat := ((13251313514242347662081735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G012082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082F01AtanP1 : Rat := ((5207833502063695520689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G012082F01AtanP2 : Rat := ((27121529785217015337147073765111842827034721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G012082F01AtanP3 : Rat := ((141244411442671556774793975981976815598831301852211248319976842769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G012082F01AtanP4 : Rat := ((735577377890413722085519451748702936273742419181314088893364943224348248518593739547841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G012082F01AtanP5 : Rat := ((3830764511937863650609264728299435337038338258637314133351892358827403222606128130976765692707737383920782449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G012082F01AtanP6 : Rat := ((19949983763786687802175776745264570324867394089037088573507293856727463503009949704751098264952407323558658054923711332417347587361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G012082F01AtanH6_exact : hsum (-q11EdgeS003G012082F01AtanDown ^ 2) 6 0 = q11EdgeS003G012082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge8 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (-5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082F01AtanH5_exact : hsum (-q11EdgeS003G012082F01AtanDown ^ 2) 5 1 = q11EdgeS003G012082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge8 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (-5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5207833502063695520689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH6)) = q11EdgeS003G012082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F01AtanDown ^ 2) 5 0 q11EdgeS003G012082F01AtanH6 q11EdgeS003G012082F01AtanH5 q11EdgeS003G012082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_da540be2d6602964 : q11EdgeS003G012082F01AtanH4 = N3.frac (13251313514242347662081735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanH4_exact : hsum (-q11EdgeS003G012082F01AtanDown ^ 2) 4 2 = q11EdgeS003G012082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge8 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (-5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F01AtanH4 = N3.frac (13251313514242347662081735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da540be2d6602964
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5207833502063695520689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5207833502063695520689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH5) = N3.frac (-5207833502063695520689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5207833502063695520689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251313514242347662081735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH5)) = N3.frac (13251313514242347662081735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251313514242347662081735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251313514242347662081735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH5)) = q11EdgeS003G012082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F01AtanDown ^ 2) 4 1 q11EdgeS003G012082F01AtanH5 q11EdgeS003G012082F01AtanH4 q11EdgeS003G012082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dd20537d3fd0e1f2 : q11EdgeS003G012082F01AtanH3 = N3.frac (144205587654498643990854034055483326750409811146719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanH3_exact : hsum (-q11EdgeS003G012082F01AtanDown ^ 2) 3 3 = q11EdgeS003G012082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge8 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (-5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F01AtanH3 = N3.frac (144205587654498643990854034055483326750409811146719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd20537d3fd0e1f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F01AtanH4 = N3.frac (13251313514242347662081735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da540be2d6602964
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5207833502063695520689 : Int) * (13251313514242347662081735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-69010634465820701615823483346956027932501515415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH4) = N3.frac (-69010634465820701615823483346956027932501515415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-69010634465820701615823483346956027932501515415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144205587654498643990854034055483326750409811146719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH4)) = N3.frac (144205587654498643990854034055483326750409811146719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144205587654498643990854034055483326750409811146719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144205587654498643990854034055483326750409811146719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH4)) = q11EdgeS003G012082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F01AtanDown ^ 2) 3 2 q11EdgeS003G012082F01AtanH4 q11EdgeS003G012082F01AtanH3 q11EdgeS003G012082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_589a6e12f8a43151 : q11EdgeS003G012082F01AtanH2 = N3.frac (174381431776937276565045697472471621006559364965306061482006826483055808259) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanH2_exact : hsum (-q11EdgeS003G012082F01AtanDown ^ 2) 2 4 = q11EdgeS003G012082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge8 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (-5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F01AtanH2 = N3.frac (174381431776937276565045697472471621006559364965306061482006826483055808259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_589a6e12f8a43151
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F01AtanH3 = N3.frac (144205587654498643990854034055483326750409811146719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd20537d3fd0e1f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5207833502063695520689 : Int) * (144205587654498643990854034055483326750409811146719 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-107285527224554412740151020215462412072308165076043074406437488982709913 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH3) = N3.frac (-107285527224554412740151020215462412072308165076043074406437488982709913) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-107285527224554412740151020215462412072308165076043074406437488982709913 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174381431776937276565045697472471621006559364965306061482006826483055808259 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH3)) = N3.frac (174381431776937276565045697472471621006559364965306061482006826483055808259) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174381431776937276565045697472471621006559364965306061482006826483055808259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174381431776937276565045697472471621006559364965306061482006826483055808259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH3)) = q11EdgeS003G012082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F01AtanDown ^ 2) 2 3 q11EdgeS003G012082F01AtanH3 q11EdgeS003G012082F01AtanH2 q11EdgeS003G012082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5220a3923cb38a3f : q11EdgeS003G012082F01AtanH1 = N3.frac (351529711464404394939234971702185500295746451115085752397556344015508751608401291546427841592964589) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanH1_exact : hsum (-q11EdgeS003G012082F01AtanDown ^ 2) 1 5 = q11EdgeS003G012082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge8 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (-5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F01AtanH1 = N3.frac (351529711464404394939234971702185500295746451115085752397556344015508751608401291546427841592964589) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5220a3923cb38a3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F01AtanH2 = N3.frac (174381431776937276565045697472471621006559364965306061482006826483055808259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_589a6e12f8a43151
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5207833502063695520689 : Int) * (174381431776937276565045697472471621006559364965306061482006826483055808259 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-908149462545768655943609815790598613699795073761954643705521275157503145404399207360902751570451 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH2) = N3.frac (-908149462545768655943609815790598613699795073761954643705521275157503145404399207360902751570451) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-908149462545768655943609815790598613699795073761954643705521275157503145404399207360902751570451 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351529711464404394939234971702185500295746451115085752397556344015508751608401291546427841592964589 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH2)) = N3.frac (351529711464404394939234971702185500295746451115085752397556344015508751608401291546427841592964589) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351529711464404394939234971702185500295746451115085752397556344015508751608401291546427841592964589 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351529711464404394939234971702185500295746451115085752397556344015508751608401291546427841592964589 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH2)) = q11EdgeS003G012082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F01AtanDown ^ 2) 1 4 q11EdgeS003G012082F01AtanH2 q11EdgeS003G012082F01AtanH1 q11EdgeS003G012082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7a502323fae061bf : q11EdgeS003G012082F01AtanH0 = N3.frac (1276382981444684642323230023830985299610107659288170286478541811464662121532672679671873960085302926711289979157814515339299) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanH0_exact : hsum (-q11EdgeS003G012082F01AtanDown ^ 2) 0 6 = q11EdgeS003G012082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge8 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (-5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F01AtanH0 = N3.frac (1276382981444684642323230023830985299610107659288170286478541811464662121532672679671873960085302926711289979157814515339299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a502323fae061bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F01AtanH1 = N3.frac (351529711464404394939234971702185500295746451115085752397556344015508751608401291546427841592964589) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5220a3923cb38a3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5207833502063695520689 : Int) * (351529711464404394939234971702185500295746451115085752397556344015508751608401291546427841592964589 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1830708208335109556449966310505578183096708162295352372634570022958451365663711669800489788365299849482090968695493881821 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH1) = N3.frac (-1830708208335109556449966310505578183096708162295352372634570022958451365663711669800489788365299849482090968695493881821) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1830708208335109556449966310505578183096708162295352372634570022958451365663711669800489788365299849482090968695493881821 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276382981444684642323230023830985299610107659288170286478541811464662121532672679671873960085302926711289979157814515339299 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH1)) = N3.frac (1276382981444684642323230023830985299610107659288170286478541811464662121532672679671873960085302926711289979157814515339299) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276382981444684642323230023830985299610107659288170286478541811464662121532672679671873960085302926711289979157814515339299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276382981444684642323230023830985299610107659288170286478541811464662121532672679671873960085302926711289979157814515339299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082F01AtanDown ^ 2)) * q11EdgeS003G012082F01AtanH1)) = q11EdgeS003G012082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F01AtanDown ^ 2) 0 5 q11EdgeS003G012082F01AtanH1 q11EdgeS003G012082F01AtanH0 q11EdgeS003G012082F01AtanH1_exact hBridge33
theorem q11EdgeS003G012082F01AtanP0_exact : (q11EdgeS003G012082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G012082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dedee8d9e73faf2b : q11EdgeS003G012082F01AtanP1 = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanP1_exact : (q11EdgeS003G012082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G012082F01AtanP1 = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dedee8d9e73faf2b
  have hBridge2 : q11EdgeS003G012082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge10 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5207833502063695520689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F01AtanP0 * (q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5207833502063695520689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5207833502063695520689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F01AtanP0 * (q11EdgeS003G012082F01AtanDown ^ 2)) = q11EdgeS003G012082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F01AtanDown ^ 2) 0 q11EdgeS003G012082F01AtanP0 q11EdgeS003G012082F01AtanP1 q11EdgeS003G012082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_380389ef9bc37ddf : q11EdgeS003G012082F01AtanP2 = N3.frac (27121529785217015337147073765111842827034721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanP2_exact : (q11EdgeS003G012082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G012082F01AtanP2 = N3.frac (27121529785217015337147073765111842827034721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_380389ef9bc37ddf
  have hBridge2 : q11EdgeS003G012082F01AtanP1 = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dedee8d9e73faf2b
  have hBridge3 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge10 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5207833502063695520689 : Int) * (5207833502063695520689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (27121529785217015337147073765111842827034721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F01AtanP1 * (q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (27121529785217015337147073765111842827034721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27121529785217015337147073765111842827034721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (27121529785217015337147073765111842827034721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F01AtanP1 * (q11EdgeS003G012082F01AtanDown ^ 2)) = q11EdgeS003G012082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F01AtanDown ^ 2) 1 q11EdgeS003G012082F01AtanP1 q11EdgeS003G012082F01AtanP2 q11EdgeS003G012082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b30053918811eb97 : q11EdgeS003G012082F01AtanP3 = N3.frac (141244411442671556774793975981976815598831301852211248319976842769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanP3_exact : (q11EdgeS003G012082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G012082F01AtanP3 = N3.frac (141244411442671556774793975981976815598831301852211248319976842769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b30053918811eb97
  have hBridge2 : q11EdgeS003G012082F01AtanP2 = N3.frac (27121529785217015337147073765111842827034721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_380389ef9bc37ddf
  have hBridge3 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge10 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27121529785217015337147073765111842827034721 : Int) * (5207833502063695520689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (141244411442671556774793975981976815598831301852211248319976842769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F01AtanP2 * (q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (141244411442671556774793975981976815598831301852211248319976842769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141244411442671556774793975981976815598831301852211248319976842769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (141244411442671556774793975981976815598831301852211248319976842769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F01AtanP2 * (q11EdgeS003G012082F01AtanDown ^ 2)) = q11EdgeS003G012082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F01AtanDown ^ 2) 2 q11EdgeS003G012082F01AtanP2 q11EdgeS003G012082F01AtanP3 q11EdgeS003G012082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4aafa5d672025e1c : q11EdgeS003G012082F01AtanP4 = N3.frac (735577377890413722085519451748702936273742419181314088893364943224348248518593739547841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanP4_exact : (q11EdgeS003G012082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G012082F01AtanP4 = N3.frac (735577377890413722085519451748702936273742419181314088893364943224348248518593739547841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4aafa5d672025e1c
  have hBridge2 : q11EdgeS003G012082F01AtanP3 = N3.frac (141244411442671556774793975981976815598831301852211248319976842769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b30053918811eb97
  have hBridge3 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge10 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141244411442671556774793975981976815598831301852211248319976842769 : Int) * (5207833502063695520689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (735577377890413722085519451748702936273742419181314088893364943224348248518593739547841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F01AtanP3 * (q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (735577377890413722085519451748702936273742419181314088893364943224348248518593739547841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (735577377890413722085519451748702936273742419181314088893364943224348248518593739547841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (735577377890413722085519451748702936273742419181314088893364943224348248518593739547841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F01AtanP3 * (q11EdgeS003G012082F01AtanDown ^ 2)) = q11EdgeS003G012082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F01AtanDown ^ 2) 3 q11EdgeS003G012082F01AtanP3 q11EdgeS003G012082F01AtanP4 q11EdgeS003G012082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1c8105dab34fb335 : q11EdgeS003G012082F01AtanP5 = N3.frac (3830764511937863650609264728299435337038338258637314133351892358827403222606128130976765692707737383920782449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanP5_exact : (q11EdgeS003G012082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G012082F01AtanP5 = N3.frac (3830764511937863650609264728299435337038338258637314133351892358827403222606128130976765692707737383920782449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c8105dab34fb335
  have hBridge2 : q11EdgeS003G012082F01AtanP4 = N3.frac (735577377890413722085519451748702936273742419181314088893364943224348248518593739547841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4aafa5d672025e1c
  have hBridge3 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge10 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (735577377890413722085519451748702936273742419181314088893364943224348248518593739547841 : Int) * (5207833502063695520689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3830764511937863650609264728299435337038338258637314133351892358827403222606128130976765692707737383920782449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F01AtanP4 * (q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (3830764511937863650609264728299435337038338258637314133351892358827403222606128130976765692707737383920782449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3830764511937863650609264728299435337038338258637314133351892358827403222606128130976765692707737383920782449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3830764511937863650609264728299435337038338258637314133351892358827403222606128130976765692707737383920782449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F01AtanP4 * (q11EdgeS003G012082F01AtanDown ^ 2)) = q11EdgeS003G012082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F01AtanDown ^ 2) 4 q11EdgeS003G012082F01AtanP4 q11EdgeS003G012082F01AtanP5 q11EdgeS003G012082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9a7aacbdcaef0c4f : q11EdgeS003G012082F01AtanP6 = N3.frac (19949983763786687802175776745264570324867394089037088573507293856727463503009949704751098264952407323558658054923711332417347587361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanP6_exact : (q11EdgeS003G012082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G012082F01AtanP6 = N3.frac (19949983763786687802175776745264570324867394089037088573507293856727463503009949704751098264952407323558658054923711332417347587361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9a7aacbdcaef0c4f
  have hBridge2 : q11EdgeS003G012082F01AtanP5 = N3.frac (3830764511937863650609264728299435337038338258637314133351892358827403222606128130976765692707737383920782449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c8105dab34fb335
  have hBridge3 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72165320633 : Int) * (72165320633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5207833502063695520689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F01AtanDown ^ 2) = (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanDown) := pow_two q11EdgeS003G012082F01AtanDown
  have hBridge10 : (q11EdgeS003G012082F01AtanDown ^ 2) = N3.frac (5207833502063695520689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3830764511937863650609264728299435337038338258637314133351892358827403222606128130976765692707737383920782449 : Int) * (5207833502063695520689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19949983763786687802175776745264570324867394089037088573507293856727463503009949704751098264952407323558658054923711332417347587361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F01AtanP5 * (q11EdgeS003G012082F01AtanDown ^ 2)) = N3.frac (19949983763786687802175776745264570324867394089037088573507293856727463503009949704751098264952407323558658054923711332417347587361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19949983763786687802175776745264570324867394089037088573507293856727463503009949704751098264952407323558658054923711332417347587361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19949983763786687802175776745264570324867394089037088573507293856727463503009949704751098264952407323558658054923711332417347587361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F01AtanP5 * (q11EdgeS003G012082F01AtanDown ^ 2)) = q11EdgeS003G012082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F01AtanDown ^ 2) 5 q11EdgeS003G012082F01AtanP5 q11EdgeS003G012082F01AtanP6 q11EdgeS003G012082F01AtanP5_exact hBridge19
def q11EdgeS003G012082F01AtanSeries : QI := ⟨((1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961 : Rat) / (6435 * 2 ^ 520)), ((1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G012082F01AtanShifted : QI := ⟨((1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961 : Rat) / (6435 * 2 ^ 520)), ((1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G012082F01AtanPositive : QI := ⟨((634142481733896720221453405454774546061308755714115636983845285223811406012853585090479794832766587766152560611916531719033314675485523708374911907883373691987314038768624901 : Rat) / (122737884521484375 * 2 ^ 520)), ((634142481734279904222073790239637953738723538498523581326897464481241993121914420501144062016672784050499295626683434955129072954099907170868210958792021326641641139143482107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G012082F01AtanValue : QI := ⟨((1655046863571 : Rat) / 1099511627776), ((1655046863573 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_271fb4b9d6ea60fc : q11EdgeS003G012082F01AtanSeries.lo = N3.frac (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92ec5d8aab9a4842 : q11EdgeS003G012082F01AtanSeries.hi = N3.frac (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanSeries_exact : atser q11EdgeS003G012082F01AtanRatio = q11EdgeS003G012082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082F01AtanRatio q11EdgeS003G012082F01AtanDown q11EdgeS003G012082F01AtanUp q11EdgeS003G012082F01AtanH0 q11EdgeS003G012082F01AtanP6 q11EdgeS003G012082F01AtanSeries
    q11EdgeS003G012082F01AtanDown_exact q11EdgeS003G012082F01AtanUp_exact q11EdgeS003G012082F01AtanH0_exact q11EdgeS003G012082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F01AtanDown = N3.frac (72165320633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082F01AtanUp = N3.frac (36082660317) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G012082F01AtanH0 = N3.frac (1276382981444684642323230023830985299610107659288170286478541811464662121532672679671873960085302926711289979157814515339299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a502323fae061bf
  have hBridge7 : q11EdgeS003G012082F01AtanP6 = N3.frac (19949983763786687802175776745264570324867394089037088573507293856727463503009949704751098264952407323558658054923711332417347587361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9a7aacbdcaef0c4f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (72165320633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72165320633 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G012082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (72165320633 : Int) * (1276382981444684642323230023830985299610107659288170286478541811464662121532672679671873960085302926711289979157814515339299 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (92110587106460156766826816693975285146672989120179929267627434298643977349415337313960085561519329737053541566963571807002009120456267 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanH0) = N3.frac (92110587106460156766826816693975285146672989120179929267627434298643977349415337313960085561519329737053541566963571807002009120456267) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (72165320633 : Int) * (19949983763786687802175776745264570324867394089037088573507293856727463503009949704751098264952407323558658054923711332417347587361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1439696974936810459461085003847842881909032467642530447135974450534888567791518381032566689749180460989827933116777752658233535613315543319513 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanP6) = N3.frac (1439696974936810459461085003847842881909032467642530447135974450534888567791518381032566689749180460989827933116777752658233535613315543319513) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1439696974936810459461085003847842881909032467642530447135974450534888567791518381032566689749180460989827933116777752658233535613315543319513 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1439696974936810459461085003847842881909032467642530447135974450534888567791518381032566689749180460989827933116777752658233535613315543319513 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanP6) / (13 : Rat)) = N3.frac (1439696974936810459461085003847842881909032467642530447135974450534888567791518381032566689749180460989827933116777752658233535613315543319513) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((92110587106460156766826816693975285146672989120179929267627434298643977349415337313960085561519329737053541566963571807002009120456267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1439696974936810459461085003847842881909032467642530447135974450534888567791518381032566689749180460989827933116777752658233535613315543319513 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanH0) - ((q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanP6) / (13 : Rat))) = N3.frac (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((92110587106460156766826816693975285146672989120179929267627434298643977349415337313960085561519329737053541566963571807002009120456267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1439696974936810459461085003847842881909032467642530447135974450534888567791518381032566689749180460989827933116777752658233535613315543319513 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1447613271167207224136945360273187204677474972240401608887236422092152460064366576705692869785454495656289401494858207399237771109149569265713262456944119623831 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanH0) + ((q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanP6) / (13 : Rat))) = N3.frac (1447613271167207224136945360273187204677474972240401608887236422092152460064366576705692869785454495656289401494858207399237771109149569265713262456944119623831) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36082660317 : Int) * 1099511627776 - (72165320633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G012082F01AtanUp - q11EdgeS003G012082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1447613271167207224136945360273187204677474972240401608887236422092152460064366576705692869785454495656289401494858207399237771109149569265713262456944119623831 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanH0) + ((q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G012082F01AtanUp - q11EdgeS003G012082F01AtanDown)) = N3.frac (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G012082F01AtanSeries.lo = N3.frac (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_271fb4b9d6ea60fc
  have hBridge52 : q11EdgeS003G012082F01AtanSeries.hi = N3.frac (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92ec5d8aab9a4842
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanH0) - ((q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanP6) / (13 : Rat))) = q11EdgeS003G012082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanH0) + ((q11EdgeS003G012082F01AtanDown * q11EdgeS003G012082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G012082F01AtanUp - q11EdgeS003G012082F01AtanDown)) = q11EdgeS003G012082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6632c0c4106a9db2 : q11EdgeS003G012082F01AtanShifted.lo = N3.frac (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1999286aa1d9e20 : q11EdgeS003G012082F01AtanShifted.hi = N3.frac (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanShifted_exact : atanS q11EdgeS003G012082F01AtanReduced = q11EdgeS003G012082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082F01AtanReduced q11EdgeS003G012082F01AtanRatio q11EdgeS003G012082F01AtanIndex q11EdgeS003G012082F01AtanSeries q11EdgeS003G012082F01AtanShifted
    q11EdgeS003G012082F01AtanIndex_exact q11EdgeS003G012082F01AtanRatio_exact q11EdgeS003G012082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F01AtanSeries.lo = N3.frac (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_271fb4b9d6ea60fc
  have hBridge5 : q11EdgeS003G012082F01AtanSeries.hi = N3.frac (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92ec5d8aab9a4842
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G012082F01AtanSeries.lo) = N3.frac (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G012082F01AtanSeries.hi) = N3.frac (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G012082F01AtanShifted.lo = N3.frac (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6632c0c4106a9db2
  have hBridge17 : q11EdgeS003G012082F01AtanShifted.hi = N3.frac (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1999286aa1d9e20
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G012082F01AtanSeries.lo) = q11EdgeS003G012082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G012082F01AtanSeries.hi) = q11EdgeS003G012082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G012082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_91bb3b8fcf1aac90 : q11EdgeS003G012082F01AtanPositive.lo = N3.frac (634142481733896720221453405454774546061308755714115636983845285223811406012853585090479794832766587766152560611916531719033314675485523708374911907883373691987314038768624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_019138327e4d5da9 : q11EdgeS003G012082F01AtanPositive.hi = N3.frac (634142481734279904222073790239637953738723538498523581326897464481241993121914420501144062016672784050499295626683434955129072954099907170868210958792021326641641139143482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F01AtanPositive_exact : atanP q11EdgeS003G012082F01AtanMagnitude = q11EdgeS003G012082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082F01AtanMagnitude q11EdgeS003G012082F01AtanReduced q11EdgeS003G012082F01AtanShifted q11EdgeS003G012082F01AtanPositive
    q11EdgeS003G012082F01AtanReduced_exact q11EdgeS003G012082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F01AtanMagnitude = N3.frac (19617342674640215324221) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (1 : Int) * 1287564213350000000000 < (19617342674640215324221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18329778461290215324220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082F01AtanShifted.lo = N3.frac (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6632c0c4106a9db2
  have hBridge24 : q11EdgeS003G012082F01AtanShifted.hi = N3.frac (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1999286aa1d9e20
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1447613271187295676058228770282127782851193997417893837935285511447931135099555843844998061550928665429502972329271693701004022727481776989209482572890096906391 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (634142481733896720221453405454774546061308755714115636983845285223811406012853585090479794832766587766152560611916531719033314675485523708374911907883373691987314038768624901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082F01AtanShifted.hi) = N3.frac (634142481733896720221453405454774546061308755714115636983845285223811406012853585090479794832766587766152560611916531719033314675485523708374911907883373691987314038768624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1447613271167205798836940172830832338203321162875948518945093455987009795449660547166010756182257273415266549806201827469583985499174437614513005274556233305961 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (634142481734279904222073790239637953738723538498523581326897464481241993121914420501144062016672784050499295626683434955129072954099907170868210958792021326641641139143482107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082F01AtanShifted.lo) = N3.frac (634142481734279904222073790239637953738723538498523581326897464481241993121914420501144062016672784050499295626683434955129072954099907170868210958792021326641641139143482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082F01AtanPositive.lo = N3.frac (634142481733896720221453405454774546061308755714115636983845285223811406012853585090479794832766587766152560611916531719033314675485523708374911907883373691987314038768624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91bb3b8fcf1aac90
  have hBridge46 : q11EdgeS003G012082F01AtanPositive.hi = N3.frac (634142481734279904222073790239637953738723538498523581326897464481241993121914420501144062016672784050499295626683434955129072954099907170868210958792021326641641139143482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_019138327e4d5da9
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (634142481733896720221453405454774546061308755714115636983845285223811406012853585090479794832766587766152560611916531719033314675485523708374911907883373691987314038768624901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (634142481733896720221453405454774546061308755714115636983845285223811406012853585090479794832766587766152560611916531719033314675485523708374911907883373691987314038768624901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082F01AtanShifted.hi) = q11EdgeS003G012082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (634142481734279904222073790239637953738723538498523581326897464481241993121914420501144062016672784050499295626683434955129072954099907170868210958792021326641641139143482107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (634142481734279904222073790239637953738723538498523581326897464481241993121914420501144062016672784050499295626683434955129072954099907170868210958792021326641641139143482107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082F01AtanShifted.lo) = q11EdgeS003G012082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082F01AtanValue_exact : atanI q11EdgeS003G012082F01AtanArgument = q11EdgeS003G012082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082F01AtanArgument q11EdgeS003G012082F01AtanMagnitude q11EdgeS003G012082F01AtanPositive q11EdgeS003G012082F01AtanValue
    q11EdgeS003G012082F01AtanMagnitude_exact q11EdgeS003G012082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F01AtanArgument = N3.frac (19617342674640215324221) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (0 : Int) * 1287564213350000000000 ≤ (19617342674640215324221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19617342674640215324221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082F01AtanPositive.lo = N3.frac (634142481733896720221453405454774546061308755714115636983845285223811406012853585090479794832766587766152560611916531719033314675485523708374911907883373691987314038768624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91bb3b8fcf1aac90
  have hBridge10 : q11EdgeS003G012082F01AtanPositive.hi = N3.frac (634142481734279904222073790239637953738723538498523581326897464481241993121914420501144062016672784050499295626683434955129072954099907170868210958792021326641641139143482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_019138327e4d5da9
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1655046863571 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (634142481733896720221453405454774546061308755714115636983845285223811406012853585090479794832766587766152560611916531719033314675485523708374911907883373691987314038768624901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 276565041690513589818295214020739148232345802756023983928850425788967144905007244107791154959403706812835922033885624477717784825302430739389428545974231908587535535676850176 rfl
  have hInt13 : (634142481733896720221453405454774546061308755714115636983845285223811406012853585090479794832766587766152560611916531719033314675485523708374911907883373691987314038768624901 : Int) * 1099511627776 < ((1655046863571 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 144720329545719868852402299960972862657936028569718454477649173285005274692274371105685705922940158212483194213331356661168476092153019346573952954778459291412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G012082F01AtanPositive.lo) = N3.frac (1655046863571) 1099511627776 := root129_rdn_cert (1655046863571 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1655046863573 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (634142481734279904222073790239637953738723538498523581326897464481241993121914420501144062016672784050499295626683434955129072954099907170868210958792021326641641139143482107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 276594934714119199800226641251650468151904528485594116963998602329835906297615469709195720771701406664809980116997867267160014560509263610349099698812877923696921888300204031 rfl
  have hInt17 : (634142481734279904222073790239637953738723538498523581326897464481241993121914420501144062016672784050499295626683434955129072954099907170868210958792021326641641139143482107 : Int) * 1099511627776 ≤ (1655046863573 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 144690436522114258870470872730061542738377302840148321442500996744136513299666145504281140110642458360509136130219113871726246356946186475614281801939813276303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G012082F01AtanPositive.hi) = N3.frac (1655046863573) 1099511627776 := root129_rup_cert (1655046863573 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082F01AtanValue.lo = N3.frac (1655046863571) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G012082F01AtanValue.hi = N3.frac (1655046863573) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655046863571 : Int) * 1099511627776 = (1655046863571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082F01AtanPositive.lo) = q11EdgeS003G012082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655046863573 : Int) * 1099511627776 = (1655046863573 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082F01AtanPositive.hi) = q11EdgeS003G012082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082F01 : EV := ⟨⟨((1939827703991 : Rat) / 1099511627776), ((1939827703997 : Rat) / 1099511627776)⟩, ⟨((186444107973 : Rat) / 137438953472), ((1491552863785 : Rat) / 1099511627776)⟩, ⟨((1655046863571 : Rat) / 1099511627776), ((1655046863573 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G012082F01AtU_exact : edge q11EdgeS003G012082F01U q11EdgeS003G012082Y = q11EdgeS003G012082F01 := by
  refine q11Edge082_exact q11EdgeS003G012082F01U q11EdgeS003G012082Y q11EdgeS003G012082F01LogArgument q11EdgeS003G012082F01AtanArgument q11EdgeS003G012082F01LogValue q11EdgeS003G012082F01AtanValue q11EdgeS003G012082F01
    q11EdgeS003G012082F01LogArgument_exact q11EdgeS003G012082F01AtanArgument_exact q11EdgeS003G012082F01LogValue_exact q11EdgeS003G012082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F01U = N3.frac (19617342674640215324221) (5063226162868732645000) := rfl
  have hBridge5 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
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
  have hInt17 : 0 < (5063226162868732645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5063226162868732644999 rfl
  have hInt18 : (0 : Int) * 5063226162868732645000 ≤ (19617342674640215324221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19617342674640215324221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082F01LogValue.lo = N3.frac (186444107973) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G012082F01LogValue.hi = N3.frac (1491552863785) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (186444107973 : Int) * (137438953472 : Int) = (186444107973 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.lo) = N3.frac (186444107973) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1491552863785 : Int) * (1099511627776 : Int) = (1491552863785 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.hi) = N3.frac (1491552863785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082F01AtanValue.lo = N3.frac (1655046863571) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G012082F01AtanValue.hi = N3.frac (1655046863573) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((186444107973 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (49005154501 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.lo) - (1 : Rat)) = N3.frac (49005154501) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (695884505016728840039762493440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19617342674640215324221 : Int) * (49005154501 : Int) * (695884505016728840039762493440000 : Int) = (961350908669804326551357912468721 : Int) * 5063226162868732645000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.lo) - (1 : Rat))) = N3.frac (961350908669804326551357912468721) (695884505016728840039762493440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (1655046863571 : Int) * (8698556312709110500497031168 : Int) = (3329654863986217791988828125 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082F01AtanValue.lo) = N3.frac (3329654863986217791988828125) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (695884505016728840039762493440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (695884505016728840039762493440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((961350908669804326551357912468721 : Int) * 8698556312709110500497031168 + (3329654863986217791988828125 : Int) * 695884505016728840039762493440000) * (695884505016728840039762493440000 : Int) = (1227723297788701749910464162468721 : Int) * 695884505016728840039762493440000 * 8698556312709110500497031168 := rfl
  have hBridge57 : ((q11EdgeS003G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F01AtanValue.lo)) = N3.frac (1227723297788701749910464162468721) (695884505016728840039762493440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1491552863785 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (392041236009 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.hi) - (1 : Rat)) = N3.frac (392041236009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19617342674640215324221 : Int) * (392041236009 : Int) * (5567076040133830720318099947520000 : Int) = (7690807269378051955085503515073989 : Int) * 5063226162868732645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.hi) - (1 : Rat))) = N3.frac (7690807269378051955085503515073989) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (1655046863573 : Int) * (8698556312709110500497031168 : Int) = (3329654863990241430155546875 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082F01AtanValue.hi) = N3.frac (3329654863990241430155546875) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7690807269378051955085503515073989 : Int) * 8698556312709110500497031168 + (3329654863990241430155546875 : Int) * 5567076040133830720318099947520000) * (5567076040133830720318099947520000 : Int) = (9821786382331806470385053515073989 : Int) * 5567076040133830720318099947520000 * 8698556312709110500497031168 := rfl
  have hBridge77 : ((q11EdgeS003G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F01AtanValue.hi)) = N3.frac (9821786382331806470385053515073989) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (695884505016728840039762493440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1939827703991 : Int) * 695884505016728840039762493440000 ≤ (1227723297788701749910464162468721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659615526068926737023554075754496 rfl
  have hInt80 : (1227723297788701749910464162468721 : Int) * 1099511627776 < ((1939827703991 : Int)+1) * 695884505016728840039762493440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36268978947802103016208417685503 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F01AtanValue.lo))) = N3.frac (1939827703991) 1099511627776 := root129_rdn_cert (1939827703991 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5567076040133830720318099947520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1939827703997 : Int)-1) * 5567076040133830720318099947520000 < (9821786382331806470385053515073989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842424032888679900902504177598463 rfl
  have hInt84 : (9821786382331806470385053515073989 : Int) * 1099511627776 ≤ (1939827703997 : Int) * 5567076040133830720318099947520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3724652007245150819415595769921536 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F01AtanValue.hi))) = N3.frac (1939827703997) 1099511627776 := root129_rup_cert (1939827703997 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082F01.g.lo = N3.frac (1939827703991) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1939827703991 : Int) * 1099511627776 = (1939827703991 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F01AtanValue.lo))) = q11EdgeS003G012082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082F01.g.hi = N3.frac (1939827703997) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1939827703997 : Int) * 1099511627776 = (1939827703997 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F01AtanValue.hi))) = q11EdgeS003G012082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082F01.l.lo = N3.frac (186444107973) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (186444107973 : Int) * 137438953472 = (186444107973 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.lo) = q11EdgeS003G012082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082F01.l.hi = N3.frac (1491552863785) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1491552863785 : Int) * 1099511627776 = (1491552863785 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F01LogValue.hi) = q11EdgeS003G012082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082F01.a.lo = N3.frac (1655046863571) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1655046863571 : Int) * 1099511627776 = (1655046863571 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G012082F01AtanValue.lo = q11EdgeS003G012082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082F01.a.hi = N3.frac (1655046863573) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1655046863573 : Int) * 1099511627776 = (1655046863573 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G012082F01AtanValue.hi = q11EdgeS003G012082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082F01_exact : edge (q11EdgeS003G012082X + frequencyEdge 1) q11EdgeS003G012082Y = q11EdgeS003G012082F01 := by
  rw [q11EdgeS003G012082F01U_exact]
  exact q11EdgeS003G012082F01AtU_exact

end Li2Lean.P0.Q11Data
end
