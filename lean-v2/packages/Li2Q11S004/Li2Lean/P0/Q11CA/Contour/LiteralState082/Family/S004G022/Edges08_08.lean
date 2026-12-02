/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G022.Coordinates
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
def q11EdgeS004G022082P08U : Rat := ((4642314197229323674519 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082P08LogArgument : Rat := ((42893126236170114164210611040180896249881361 : Rat) / 33801956577382884354898591649445684025000000)
def q11EdgeS004G022082P08AtanArgument : Rat := ((4642314197229323674519 : Rat) / 4619745136950000000000)
theorem q11EdgeS004G022082P08U_exact : q11EdgeS004G022082X - pinnedEdge 8 = q11EdgeS004G022082P08U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 32 - (40 : Int) * 5813945009834792405000) * (5813945009834792405000 : Int) = (4642314197229323674519 : Int) * 5813945009834792405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G022082X - pinnedEdge 8) = N3.frac (4642314197229323674519) (5813945009834792405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082P08U = N3.frac (4642314197229323674519) (5813945009834792405000) := rfl
  have hInt9 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4642314197229323674519 : Int) * 5813945009834792405000 = (4642314197229323674519 : Int) * 5813945009834792405000 := rfl
  have hBridge12 : (q11EdgeS004G022082X - pinnedEdge 8) = q11EdgeS004G022082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082P08LogArgument_exact : q11EdgeS004G022082P08U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082P08LogArgument := by
  have hBridge1 : q11EdgeS004G022082P08U = N3.frac (4642314197229323674519) (5813945009834792405000) := rfl
  have hInt2 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4642314197229323674519 : Int) * (4642314197229323674519 : Int) * (33801956577382884354898591649445684025000000 : Int) = (21551081105796939908908111040180896249881361 : Int) * 5813945009834792405000 * 5813945009834792405000 := rfl
  have hBridge6 : (q11EdgeS004G022082P08U * q11EdgeS004G022082P08U) = N3.frac (21551081105796939908908111040180896249881361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08U ^ 2) = (q11EdgeS004G022082P08U * q11EdgeS004G022082P08U) := pow_two q11EdgeS004G022082P08U
  have hBridge8 : (q11EdgeS004G022082P08U ^ 2) = N3.frac (21551081105796939908908111040180896249881361) (33801956577382884354898591649445684025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt10 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923949027390000000 : Int) * (923949027390000000 : Int) * (1352078263095315374195943665977827361 : Int) = (853681805214926970212100000000000000 : Int) * 1162789001966958481 * 1162789001966958481 := rfl
  have hBridge14 : (q11EdgeS004G022082Y * q11EdgeS004G022082Y) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G022082Y ^ 2) = (q11EdgeS004G022082Y * q11EdgeS004G022082Y) := pow_two q11EdgeS004G022082Y
  have hBridge16 : (q11EdgeS004G022082Y ^ 2) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := hBridge15.trans hBridge14
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((21551081105796939908908111040180896249881361 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 33801956577382884354898591649445684025000000) * (33801956577382884354898591649445684025000000 : Int) = (42893126236170114164210611040180896249881361 : Int) * 33801956577382884354898591649445684025000000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082P08U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (42893126236170114164210611040180896249881361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082P08LogArgument = N3.frac (42893126236170114164210611040180896249881361) (33801956577382884354898591649445684025000000) := rfl
  have hInt23 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42893126236170114164210611040180896249881361 : Int) * 33801956577382884354898591649445684025000000 = (42893126236170114164210611040180896249881361 : Int) * 33801956577382884354898591649445684025000000 := rfl
  have hBridge26 : ((q11EdgeS004G022082P08U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082P08AtanArgument_exact : q11EdgeS004G022082P08U / q11EdgeS004G022082Y = q11EdgeS004G022082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G022082P08U = N3.frac (4642314197229323674519) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4642314197229323674519 : Int) * 1162789001966958481 * (4619745136950000000000 : Int) = (4642314197229323674519 : Int) * 5813945009834792405000 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082P08U / q11EdgeS004G022082Y) = N3.frac (4642314197229323674519) (4619745136950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082P08AtanArgument = N3.frac (4642314197229323674519) (4619745136950000000000) := rfl
  have hInt10 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4642314197229323674519 : Int) * 4619745136950000000000 = (4642314197229323674519 : Int) * 4619745136950000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082P08U / q11EdgeS004G022082Y) = q11EdgeS004G022082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082P08LogK : Int := 0
def q11EdgeS004G022082P08LogDown : Rat := ((1395229620521 : Rat) / 1099511627776)
def q11EdgeS004G022082P08LogUp : Rat := ((697614810261 : Rat) / 549755813888)
def q11EdgeS004G022082P08LogY : Rat := ((295717992745 : Rat) / 2494741248297)
theorem q11EdgeS004G022082P08LogK_exact : logRed q11EdgeS004G022082P08LogArgument = q11EdgeS004G022082P08LogK := by
  have hBridge1 : q11EdgeS004G022082P08LogArgument = N3.frac (42893126236170114164210611040180896249881361) (33801956577382884354898591649445684025000000) := rfl
  have hInt2 : (33801956577382884354898591649445684025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10641318046181620332209422146756994839672241 : Int) * 42893126236170114164210611040180896249881361 + (-13503342542588496711434455814622052472417295 : Int) * 33801956577382884354898591649445684025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082P08LogArgument.num = (42893126236170114164210611040180896249881361 : Int) ∧ q11EdgeS004G022082P08LogArgument.den = (33801956577382884354898591649445684025000000 : Nat) := N3.canonical hInt2 (10641318046181620332209422146756994839672241) (-13503342542588496711434455814622052472417295) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 42893126236170114164210611040180896249881361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (42893126236170114164210611040180896249881361 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 42893126236170114164210611040180896249881361 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33801956577382884354898591649445684025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33801956577382884354898591649445684025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33801956577382884354898591649445684025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42893126236170114164210611040180896249881361 : Int) * 1 * (33801956577382884354898591649445684025000000 : Int) = (42893126236170114164210611040180896249881361 : Int) * 33801956577382884354898591649445684025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082P08LogArgument / pow2z (0 : Int)) = N3.frac (42893126236170114164210611040180896249881361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (42893126236170114164210611040180896249881361 : Int) * 3 ≤ (4 : Int) * 33801956577382884354898591649445684025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6528447601021194926962533477240047350355917 rfl
  have hBridge42 : (q11EdgeS004G022082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt45 : (2 : Int) * 33801956577382884354898591649445684025000000 ≤ (42893126236170114164210611040180896249881361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61075465553744573782834649821651320699644083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G022082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 42893126236170114164210611040180896249881361 : Int) - (Nat.log2 33801956577382884354898591649445684025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G022082P08LogDown_exact : rdn (q11EdgeS004G022082P08LogArgument / pow2z q11EdgeS004G022082P08LogK) = q11EdgeS004G022082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G022082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P08LogArgument = N3.frac (42893126236170114164210611040180896249881361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42893126236170114164210611040180896249881361 : Int) * 1 * (33801956577382884354898591649445684025000000 : Int) = (42893126236170114164210611040180896249881361 : Int) * 33801956577382884354898591649445684025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P08LogArgument / pow2z q11EdgeS004G022082P08LogK) = N3.frac (42893126236170114164210611040180896249881361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33801956577382884354898591649445684025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1395229620521 : Int) * 33801956577382884354898591649445684025000000 ≤ (42893126236170114164210611040180896249881361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3612722929372792387452595003607402967283136 rfl
  have hInt18 : (42893126236170114164210611040180896249881361 : Int) * 1099511627776 < ((1395229620521 : Int)+1) * 33801956577382884354898591649445684025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30189233648010091967445996645838281057716863 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082P08LogArgument / pow2z q11EdgeS004G022082P08LogK)) = N3.frac (1395229620521) 1099511627776 := root129_rdn_cert (1395229620521 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P08LogDown = N3.frac (1395229620521) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1395229620521 : Int) * 1099511627776 = (1395229620521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082P08LogArgument / pow2z q11EdgeS004G022082P08LogK)) = q11EdgeS004G022082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P08LogUp_exact : rup (q11EdgeS004G022082P08LogArgument / pow2z q11EdgeS004G022082P08LogK) = q11EdgeS004G022082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G022082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P08LogArgument = N3.frac (42893126236170114164210611040180896249881361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42893126236170114164210611040180896249881361 : Int) * 1 * (33801956577382884354898591649445684025000000 : Int) = (42893126236170114164210611040180896249881361 : Int) * 33801956577382884354898591649445684025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P08LogArgument / pow2z q11EdgeS004G022082P08LogK) = N3.frac (42893126236170114164210611040180896249881361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33801956577382884354898591649445684025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1395229620522 : Int)-1) * 33801956577382884354898591649445684025000000 < (42893126236170114164210611040180896249881361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3612722929372792387452595003607402967283135 rfl
  have hInt18 : (42893126236170114164210611040180896249881361 : Int) * 1099511627776 ≤ (1395229620522 : Int) * 33801956577382884354898591649445684025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30189233648010091967445996645838281057716864 rfl
  have hBridge19 : (rup (q11EdgeS004G022082P08LogArgument / pow2z q11EdgeS004G022082P08LogK)) = N3.frac (1395229620522) 1099511627776 := root129_rup_cert (1395229620522 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P08LogUp = N3.frac (697614810261) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1395229620522 : Int) * 549755813888 = (697614810261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082P08LogArgument / pow2z q11EdgeS004G022082P08LogK)) = q11EdgeS004G022082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P08LogY_exact : logCoordinate q11EdgeS004G022082P08LogDown = q11EdgeS004G022082P08LogY := by
  have hBridge1 : q11EdgeS004G022082P08LogDown = N3.frac (1395229620521) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1395229620521 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (295717992745 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082P08LogDown - (1 : Rat)) = N3.frac (295717992745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1395229620521 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2494741248297 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082P08LogDown + (1 : Rat)) = N3.frac (2494741248297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (295717992745 : Int) * 1099511627776 * (2494741248297 : Int) = (295717992745 : Int) * 1099511627776 * (2494741248297 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082P08LogDown - (1 : Rat)) / (q11EdgeS004G022082P08LogDown + (1 : Rat))) = N3.frac (295717992745) (2494741248297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082P08LogDown = ((q11EdgeS004G022082P08LogDown - (1 : Rat)) / (q11EdgeS004G022082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082P08LogDown = N3.frac (295717992745) (2494741248297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt23 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295717992745 : Int) * 2494741248297 = (295717992745 : Int) * 2494741248297 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082P08LogDown = q11EdgeS004G022082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082P08LogH0 : Rat := ((103203477952370122759317196034143651888586223589011620777902715822764251025893166601195801105206586158740236100014403008544964 : Rat) / 102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539)
def q11EdgeS004G022082P08LogH1 : Rat := ((5548279432781184481615564799994839764482549510253135209744805682630080134790489466213264582078389177 : Rat) / 16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371)
def q11EdgeS004G022082P08LogH2 : Rat := ((2678739259110168910403942034474455093039794282017319030620167981534609411744 : Rat) / 13259151597456666570713766542426663756682977215848866692193966081057273113095)
def q11EdgeS004G022082P08LogH3 : Rat := ((430793478850443285963623082672345338109923528096791 : Rat) / 2982584497789254279077221437061171485019220607763437)
def q11EdgeS004G022082P08LogH4 : Rat := ((7694235004066377634790836 : Rat) / 68461072855499211859402299)
def q11EdgeS004G022082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P08LogP1 : Rat := ((87449131233131872635025 : Rat) / 6223733895954473805400209)
def q11EdgeS004G022082P08LogP2 : Rat := ((7647350553429520395021702864863518436856750625 : Rat) / 38734863607652652975028849831963266039210657243681)
def q11EdgeS004G022082P08LogP3 : Rat := ((668754162132621783508943536617695379267653153090840739408378065640625 : Rat) / 241075483590121210376613937135030250121508676651797576221708474201041329329)
def q11EdgeS004G022082P08LogP4 : Rat := ((58481970487038791869972483470971023646422426082273963566871847133384106016218066633437890625 : Rat) / 1500389658703453898390316506168177966608478828204839108125127824334004832794280885773433276214429761)
def q11EdgeS004G022082P08LogP5 : Rat := ((5114197511893200407348577267245154211365901136406693204260159686279935780686606890078861235052287876036396494140625 : Rat) / 9338025976012250408107505233175605133190904849811357228516954747817179304182671976033173771107349377708951822927411325220049)
def q11EdgeS004G022082P08LogP6 : Rat := ((447232129369704983404526446133259463270975740767448045266207571671922761473532405247175265217605002049519343996392411340128621191650390625 : Rat) / 58117388788210800988416676535077952247121052646009058837215830351325941868963631366403944091844677150045652171042714605473621721345683990371435590241)
theorem q11EdgeS004G022082P08LogH6_exact : hsum (q11EdgeS004G022082P08LogY ^ 2) 6 0 = q11EdgeS004G022082P08LogH6 := by
  have hBridge1 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt2 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge6 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge8 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082P08LogH5_exact : hsum (q11EdgeS004G022082P08LogY ^ 2) 5 1 = q11EdgeS004G022082P08LogH5 := by
  have hBridge1 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt2 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge6 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge8 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87449131233131872635025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6223733895954473805400209 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH6)) = q11EdgeS004G022082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P08LogY ^ 2) 5 0 q11EdgeS004G022082P08LogH6 q11EdgeS004G022082P08LogH5 q11EdgeS004G022082P08LogH6_exact hBridge32
theorem q11EdgeS004G022082P08LogH4_exact : hsum (q11EdgeS004G022082P08LogY ^ 2) 4 2 = q11EdgeS004G022082P08LogH4 := by
  have hBridge1 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt2 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge6 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge8 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P08LogH4 = N3.frac (7694235004066377634790836) (68461072855499211859402299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68461072855499211859402299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87449131233131872635025 : Int) * (1 : Int) * (68461072855499211859402299 : Int) = (87449131233131872635025 : Int) * 6223733895954473805400209 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH5) = N3.frac (87449131233131872635025) (68461072855499211859402299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68461072855499211859402299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68461072855499211859402299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68461072855499211859402299 + (87449131233131872635025 : Int) * 9) * (68461072855499211859402299 : Int) = (7694235004066377634790836 : Int) * 9 * 68461072855499211859402299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH5)) = N3.frac (7694235004066377634790836) (68461072855499211859402299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68461072855499211859402299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68461072855499211859402299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7694235004066377634790836 : Int) * 68461072855499211859402299 = (7694235004066377634790836 : Int) * 68461072855499211859402299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH5)) = q11EdgeS004G022082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P08LogY ^ 2) 4 1 q11EdgeS004G022082P08LogH5 q11EdgeS004G022082P08LogH4 q11EdgeS004G022082P08LogH5_exact hBridge32
theorem q11EdgeS004G022082P08LogH3_exact : hsum (q11EdgeS004G022082P08LogY ^ 2) 3 3 = q11EdgeS004G022082P08LogH3 := by
  have hBridge1 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt2 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge6 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge8 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P08LogH3 = N3.frac (430793478850443285963623082672345338109923528096791) (2982584497789254279077221437061171485019220607763437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P08LogH4 = N3.frac (7694235004066377634790836) (68461072855499211859402299) := rfl
  have hInt19 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68461072855499211859402299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (426083499684179182725317348151595926431317229680491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87449131233131872635025 : Int) * (7694235004066377634790836 : Int) * (426083499684179182725317348151595926431317229680491 : Int) = (672854166609157605472247788678487382658042630900 : Int) * 6223733895954473805400209 * 68461072855499211859402299 := rfl
  have hBridge23 : ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH4) = N3.frac (672854166609157605472247788678487382658042630900) (426083499684179182725317348151595926431317229680491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (426083499684179182725317348151595926431317229680491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2982584497789254279077221437061171485019220607763437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 426083499684179182725317348151595926431317229680491 + (672854166609157605472247788678487382658042630900 : Int) * 7) * (2982584497789254279077221437061171485019220607763437 : Int) = (430793478850443285963623082672345338109923528096791 : Int) * 7 * 426083499684179182725317348151595926431317229680491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH4)) = N3.frac (430793478850443285963623082672345338109923528096791) (2982584497789254279077221437061171485019220607763437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2982584497789254279077221437061171485019220607763437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2982584497789254279077221437061171485019220607763437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (430793478850443285963623082672345338109923528096791 : Int) * 2982584497789254279077221437061171485019220607763437 = (430793478850443285963623082672345338109923528096791 : Int) * 2982584497789254279077221437061171485019220607763437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH4)) = q11EdgeS004G022082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P08LogY ^ 2) 3 2 q11EdgeS004G022082P08LogH4 q11EdgeS004G022082P08LogH3 q11EdgeS004G022082P08LogH4_exact hBridge32
theorem q11EdgeS004G022082P08LogH2_exact : hsum (q11EdgeS004G022082P08LogY ^ 2) 2 4 = q11EdgeS004G022082P08LogH2 := by
  have hBridge1 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt2 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge6 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge8 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P08LogH2 = N3.frac (2678739259110168910403942034474455093039794282017319030620167981534609411744) (13259151597456666570713766542426663756682977215848866692193966081057273113095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P08LogH3 = N3.frac (430793478850443285963623082672345338109923528096791) (2982584497789254279077221437061171485019220607763437) := rfl
  have hInt19 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2982584497789254279077221437061171485019220607763437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2651830319491333314142753308485332751336595443169773338438793216211454622619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87449131233131872635025 : Int) * (430793478850443285963623082672345338109923528096791 : Int) * (2651830319491333314142753308485332751336595443169773338438793216211454622619 : Int) = (5381787923767119252237745197824468340639767769509138436274953064630957825 : Int) * 6223733895954473805400209 * 2982584497789254279077221437061171485019220607763437 := rfl
  have hBridge23 : ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH3) = N3.frac (5381787923767119252237745197824468340639767769509138436274953064630957825) (2651830319491333314142753308485332751336595443169773338438793216211454622619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2651830319491333314142753308485332751336595443169773338438793216211454622619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13259151597456666570713766542426663756682977215848866692193966081057273113095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2651830319491333314142753308485332751336595443169773338438793216211454622619 + (5381787923767119252237745197824468340639767769509138436274953064630957825 : Int) * 5) * (13259151597456666570713766542426663756682977215848866692193966081057273113095 : Int) = (2678739259110168910403942034474455093039794282017319030620167981534609411744 : Int) * 5 * 2651830319491333314142753308485332751336595443169773338438793216211454622619 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH3)) = N3.frac (2678739259110168910403942034474455093039794282017319030620167981534609411744) (13259151597456666570713766542426663756682977215848866692193966081057273113095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13259151597456666570713766542426663756682977215848866692193966081057273113095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13259151597456666570713766542426663756682977215848866692193966081057273113095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2678739259110168910403942034474455093039794282017319030620167981534609411744 : Int) * 13259151597456666570713766542426663756682977215848866692193966081057273113095 = (2678739259110168910403942034474455093039794282017319030620167981534609411744 : Int) * 13259151597456666570713766542426663756682977215848866692193966081057273113095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH3)) = q11EdgeS004G022082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P08LogY ^ 2) 2 3 q11EdgeS004G022082P08LogH3 q11EdgeS004G022082P08LogH2 q11EdgeS004G022082P08LogH3_exact hBridge32
theorem q11EdgeS004G022082P08LogH1_exact : hsum (q11EdgeS004G022082P08LogY ^ 2) 1 5 = q11EdgeS004G022082P08LogH1 := by
  have hBridge1 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt2 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge6 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge8 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P08LogH1 = N3.frac (5548279432781184481615564799994839764482549510253135209744805682630080134790489466213264582078389177) (16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P08LogH2 = N3.frac (2678739259110168910403942034474455093039794282017319030620167981534609411744) (13259151597456666570713766542426663756682977215848866692193966081057273113095) := rfl
  have hInt19 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13259151597456666570713766542426663756682977215848866692193966081057273113095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87449131233131872635025 : Int) * (2678739259110168910403942034474455093039794282017319030620167981534609411744 : Int) * (16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 : Int) = (46850684201853520851070944044853886918127140168725146619336993405395747878126218377342569292146720 : Int) * 6223733895954473805400209 * 13259151597456666570713766542426663756682977215848866692193966081057273113095 := rfl
  have hBridge23 : ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH2) = N3.frac (46850684201853520851070944044853886918127140168725146619336993405395747878126218377342569292146720) (16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 + (46850684201853520851070944044853886918127140168725146619336993405395747878126218377342569292146720 : Int) * 3) * (16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 : Int) = (5548279432781184481615564799994839764482549510253135209744805682630080134790489466213264582078389177 : Int) * 3 * 16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH2)) = N3.frac (5548279432781184481615564799994839764482549510253135209744805682630080134790489466213264582078389177) (16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5548279432781184481615564799994839764482549510253135209744805682630080134790489466213264582078389177 : Int) * 16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 = (5548279432781184481615564799994839764482549510253135209744805682630080134790489466213264582078389177 : Int) * 16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH2)) = q11EdgeS004G022082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P08LogY ^ 2) 1 4 q11EdgeS004G022082P08LogH2 q11EdgeS004G022082P08LogH1 q11EdgeS004G022082P08LogH2_exact hBridge32
theorem q11EdgeS004G022082P08LogH0_exact : hsum (q11EdgeS004G022082P08LogY ^ 2) 0 6 = q11EdgeS004G022082P08LogH0 := by
  have hBridge1 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt2 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge6 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge8 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P08LogH0 = N3.frac (103203477952370122759317196034143651888586223589011620777902715822764251025893166601195801105206586158740236100014403008544964) (102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P08LogH1 = N3.frac (5548279432781184481615564799994839764482549510253135209744805682630080134790489466213264582078389177) (16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371) := rfl
  have hInt19 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87449131233131872635025 : Int) * (5548279432781184481615564799994839764482549510253135209744805682630080134790489466213264582078389177 : Int) * (102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 : Int) = (485192216235368270134638469211995423486270241086691264216213596775278679883774864830889623025743003941766047812878431124425 : Int) * 6223733895954473805400209 * 16504286245737992882293481567849957632693267110253230189376406067674053160737089743507766038358727371 := rfl
  have hBridge23 : ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH1) = N3.frac (485192216235368270134638469211995423486270241086691264216213596775278679883774864830889623025743003941766047812878431124425) (102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 + (485192216235368270134638469211995423486270241086691264216213596775278679883774864830889623025743003941766047812878431124425 : Int) * 1) * (102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 : Int) = (103203477952370122759317196034143651888586223589011620777902715822764251025893166601195801105206586158740236100014403008544964 : Int) * 1 * 102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH1)) = N3.frac (103203477952370122759317196034143651888586223589011620777902715822764251025893166601195801105206586158740236100014403008544964) (102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103203477952370122759317196034143651888586223589011620777902715822764251025893166601195801105206586158740236100014403008544964 : Int) * 102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 = (103203477952370122759317196034143651888586223589011620777902715822764251025893166601195801105206586158740236100014403008544964 : Int) * 102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P08LogY ^ 2) * q11EdgeS004G022082P08LogH1)) = q11EdgeS004G022082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P08LogY ^ 2) 0 5 q11EdgeS004G022082P08LogH1 q11EdgeS004G022082P08LogH0 q11EdgeS004G022082P08LogH1_exact hBridge32
theorem q11EdgeS004G022082P08LogP0_exact : (q11EdgeS004G022082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P08LogP0 := by
  have hBridge1 : q11EdgeS004G022082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082P08LogP1_exact : (q11EdgeS004G022082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P08LogP1 := by
  have hBridge1 : q11EdgeS004G022082P08LogP1 = N3.frac (87449131233131872635025) (6223733895954473805400209) := rfl
  have hBridge2 : q11EdgeS004G022082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt4 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge8 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge10 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (87449131233131872635025 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 1 * 6223733895954473805400209 := rfl
  have hBridge15 : (q11EdgeS004G022082P08LogP0 * (q11EdgeS004G022082P08LogY ^ 2)) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87449131233131872635025 : Int) * 6223733895954473805400209 = (87449131233131872635025 : Int) * 6223733895954473805400209 := rfl
  have hBridge19 : (q11EdgeS004G022082P08LogP0 * (q11EdgeS004G022082P08LogY ^ 2)) = q11EdgeS004G022082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P08LogY ^ 2) 0 q11EdgeS004G022082P08LogP0 q11EdgeS004G022082P08LogP1 q11EdgeS004G022082P08LogP0_exact hBridge19
theorem q11EdgeS004G022082P08LogP2_exact : (q11EdgeS004G022082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P08LogP2 := by
  have hBridge1 : q11EdgeS004G022082P08LogP2 = N3.frac (7647350553429520395021702864863518436856750625) (38734863607652652975028849831963266039210657243681) := rfl
  have hBridge2 : q11EdgeS004G022082P08LogP1 = N3.frac (87449131233131872635025) (6223733895954473805400209) := rfl
  have hBridge3 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt4 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge8 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge10 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge9.trans hBridge8
  have hInt11 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38734863607652652975028849831963266039210657243681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87449131233131872635025 : Int) * (87449131233131872635025 : Int) * (38734863607652652975028849831963266039210657243681 : Int) = (7647350553429520395021702864863518436856750625 : Int) * 6223733895954473805400209 * 6223733895954473805400209 := rfl
  have hBridge15 : (q11EdgeS004G022082P08LogP1 * (q11EdgeS004G022082P08LogY ^ 2)) = N3.frac (7647350553429520395021702864863518436856750625) (38734863607652652975028849831963266039210657243681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38734863607652652975028849831963266039210657243681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38734863607652652975028849831963266039210657243681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7647350553429520395021702864863518436856750625 : Int) * 38734863607652652975028849831963266039210657243681 = (7647350553429520395021702864863518436856750625 : Int) * 38734863607652652975028849831963266039210657243681 := rfl
  have hBridge19 : (q11EdgeS004G022082P08LogP1 * (q11EdgeS004G022082P08LogY ^ 2)) = q11EdgeS004G022082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P08LogY ^ 2) 1 q11EdgeS004G022082P08LogP1 q11EdgeS004G022082P08LogP2 q11EdgeS004G022082P08LogP1_exact hBridge19
theorem q11EdgeS004G022082P08LogP3_exact : (q11EdgeS004G022082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P08LogP3 := by
  have hBridge1 : q11EdgeS004G022082P08LogP3 = N3.frac (668754162132621783508943536617695379267653153090840739408378065640625) (241075483590121210376613937135030250121508676651797576221708474201041329329) := rfl
  have hBridge2 : q11EdgeS004G022082P08LogP2 = N3.frac (7647350553429520395021702864863518436856750625) (38734863607652652975028849831963266039210657243681) := rfl
  have hBridge3 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt4 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge8 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge10 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge9.trans hBridge8
  have hInt11 : (38734863607652652975028849831963266039210657243681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (241075483590121210376613937135030250121508676651797576221708474201041329329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7647350553429520395021702864863518436856750625 : Int) * (87449131233131872635025 : Int) * (241075483590121210376613937135030250121508676651797576221708474201041329329 : Int) = (668754162132621783508943536617695379267653153090840739408378065640625 : Int) * 38734863607652652975028849831963266039210657243681 * 6223733895954473805400209 := rfl
  have hBridge15 : (q11EdgeS004G022082P08LogP2 * (q11EdgeS004G022082P08LogY ^ 2)) = N3.frac (668754162132621783508943536617695379267653153090840739408378065640625) (241075483590121210376613937135030250121508676651797576221708474201041329329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241075483590121210376613937135030250121508676651797576221708474201041329329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241075483590121210376613937135030250121508676651797576221708474201041329329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (668754162132621783508943536617695379267653153090840739408378065640625 : Int) * 241075483590121210376613937135030250121508676651797576221708474201041329329 = (668754162132621783508943536617695379267653153090840739408378065640625 : Int) * 241075483590121210376613937135030250121508676651797576221708474201041329329 := rfl
  have hBridge19 : (q11EdgeS004G022082P08LogP2 * (q11EdgeS004G022082P08LogY ^ 2)) = q11EdgeS004G022082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P08LogY ^ 2) 2 q11EdgeS004G022082P08LogP2 q11EdgeS004G022082P08LogP3 q11EdgeS004G022082P08LogP2_exact hBridge19
theorem q11EdgeS004G022082P08LogP4_exact : (q11EdgeS004G022082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P08LogP4 := by
  have hBridge1 : q11EdgeS004G022082P08LogP4 = N3.frac (58481970487038791869972483470971023646422426082273963566871847133384106016218066633437890625) (1500389658703453898390316506168177966608478828204839108125127824334004832794280885773433276214429761) := rfl
  have hBridge2 : q11EdgeS004G022082P08LogP3 = N3.frac (668754162132621783508943536617695379267653153090840739408378065640625) (241075483590121210376613937135030250121508676651797576221708474201041329329) := rfl
  have hBridge3 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt4 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge8 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge10 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge9.trans hBridge8
  have hInt11 : (241075483590121210376613937135030250121508676651797576221708474201041329329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1500389658703453898390316506168177966608478828204839108125127824334004832794280885773433276214429761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (668754162132621783508943536617695379267653153090840739408378065640625 : Int) * (87449131233131872635025 : Int) * (1500389658703453898390316506168177966608478828204839108125127824334004832794280885773433276214429761 : Int) = (58481970487038791869972483470971023646422426082273963566871847133384106016218066633437890625 : Int) * 241075483590121210376613937135030250121508676651797576221708474201041329329 * 6223733895954473805400209 := rfl
  have hBridge15 : (q11EdgeS004G022082P08LogP3 * (q11EdgeS004G022082P08LogY ^ 2)) = N3.frac (58481970487038791869972483470971023646422426082273963566871847133384106016218066633437890625) (1500389658703453898390316506168177966608478828204839108125127824334004832794280885773433276214429761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1500389658703453898390316506168177966608478828204839108125127824334004832794280885773433276214429761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1500389658703453898390316506168177966608478828204839108125127824334004832794280885773433276214429761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58481970487038791869972483470971023646422426082273963566871847133384106016218066633437890625 : Int) * 1500389658703453898390316506168177966608478828204839108125127824334004832794280885773433276214429761 = (58481970487038791869972483470971023646422426082273963566871847133384106016218066633437890625 : Int) * 1500389658703453898390316506168177966608478828204839108125127824334004832794280885773433276214429761 := rfl
  have hBridge19 : (q11EdgeS004G022082P08LogP3 * (q11EdgeS004G022082P08LogY ^ 2)) = q11EdgeS004G022082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P08LogY ^ 2) 3 q11EdgeS004G022082P08LogP3 q11EdgeS004G022082P08LogP4 q11EdgeS004G022082P08LogP3_exact hBridge19
theorem q11EdgeS004G022082P08LogP5_exact : (q11EdgeS004G022082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P08LogP5 := by
  have hBridge1 : q11EdgeS004G022082P08LogP5 = N3.frac (5114197511893200407348577267245154211365901136406693204260159686279935780686606890078861235052287876036396494140625) (9338025976012250408107505233175605133190904849811357228516954747817179304182671976033173771107349377708951822927411325220049) := rfl
  have hBridge2 : q11EdgeS004G022082P08LogP4 = N3.frac (58481970487038791869972483470971023646422426082273963566871847133384106016218066633437890625) (1500389658703453898390316506168177966608478828204839108125127824334004832794280885773433276214429761) := rfl
  have hBridge3 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt4 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge8 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge10 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge9.trans hBridge8
  have hInt11 : (1500389658703453898390316506168177966608478828204839108125127824334004832794280885773433276214429761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9338025976012250408107505233175605133190904849811357228516954747817179304182671976033173771107349377708951822927411325220049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58481970487038791869972483470971023646422426082273963566871847133384106016218066633437890625 : Int) * (87449131233131872635025 : Int) * (9338025976012250408107505233175605133190904849811357228516954747817179304182671976033173771107349377708951822927411325220049 : Int) = (5114197511893200407348577267245154211365901136406693204260159686279935780686606890078861235052287876036396494140625 : Int) * 1500389658703453898390316506168177966608478828204839108125127824334004832794280885773433276214429761 * 6223733895954473805400209 := rfl
  have hBridge15 : (q11EdgeS004G022082P08LogP4 * (q11EdgeS004G022082P08LogY ^ 2)) = N3.frac (5114197511893200407348577267245154211365901136406693204260159686279935780686606890078861235052287876036396494140625) (9338025976012250408107505233175605133190904849811357228516954747817179304182671976033173771107349377708951822927411325220049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9338025976012250408107505233175605133190904849811357228516954747817179304182671976033173771107349377708951822927411325220049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9338025976012250408107505233175605133190904849811357228516954747817179304182671976033173771107349377708951822927411325220049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5114197511893200407348577267245154211365901136406693204260159686279935780686606890078861235052287876036396494140625 : Int) * 9338025976012250408107505233175605133190904849811357228516954747817179304182671976033173771107349377708951822927411325220049 = (5114197511893200407348577267245154211365901136406693204260159686279935780686606890078861235052287876036396494140625 : Int) * 9338025976012250408107505233175605133190904849811357228516954747817179304182671976033173771107349377708951822927411325220049 := rfl
  have hBridge19 : (q11EdgeS004G022082P08LogP4 * (q11EdgeS004G022082P08LogY ^ 2)) = q11EdgeS004G022082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P08LogY ^ 2) 4 q11EdgeS004G022082P08LogP4 q11EdgeS004G022082P08LogP5 q11EdgeS004G022082P08LogP4_exact hBridge19
theorem q11EdgeS004G022082P08LogP6_exact : (q11EdgeS004G022082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P08LogP6 := by
  have hBridge1 : q11EdgeS004G022082P08LogP6 = N3.frac (447232129369704983404526446133259463270975740767448045266207571671922761473532405247175265217605002049519343996392411340128621191650390625) (58117388788210800988416676535077952247121052646009058837215830351325941868963631366403944091844677150045652171042714605473621721345683990371435590241) := rfl
  have hBridge2 : q11EdgeS004G022082P08LogP5 = N3.frac (5114197511893200407348577267245154211365901136406693204260159686279935780686606890078861235052287876036396494140625) (9338025976012250408107505233175605133190904849811357228516954747817179304182671976033173771107349377708951822927411325220049) := rfl
  have hBridge3 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hInt4 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge8 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge10 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge9.trans hBridge8
  have hInt11 : (9338025976012250408107505233175605133190904849811357228516954747817179304182671976033173771107349377708951822927411325220049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58117388788210800988416676535077952247121052646009058837215830351325941868963631366403944091844677150045652171042714605473621721345683990371435590241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5114197511893200407348577267245154211365901136406693204260159686279935780686606890078861235052287876036396494140625 : Int) * (87449131233131872635025 : Int) * (58117388788210800988416676535077952247121052646009058837215830351325941868963631366403944091844677150045652171042714605473621721345683990371435590241 : Int) = (447232129369704983404526446133259463270975740767448045266207571671922761473532405247175265217605002049519343996392411340128621191650390625 : Int) * 9338025976012250408107505233175605133190904849811357228516954747817179304182671976033173771107349377708951822927411325220049 * 6223733895954473805400209 := rfl
  have hBridge15 : (q11EdgeS004G022082P08LogP5 * (q11EdgeS004G022082P08LogY ^ 2)) = N3.frac (447232129369704983404526446133259463270975740767448045266207571671922761473532405247175265217605002049519343996392411340128621191650390625) (58117388788210800988416676535077952247121052646009058837215830351325941868963631366403944091844677150045652171042714605473621721345683990371435590241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58117388788210800988416676535077952247121052646009058837215830351325941868963631366403944091844677150045652171042714605473621721345683990371435590241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58117388788210800988416676535077952247121052646009058837215830351325941868963631366403944091844677150045652171042714605473621721345683990371435590241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (447232129369704983404526446133259463270975740767448045266207571671922761473532405247175265217605002049519343996392411340128621191650390625 : Int) * 58117388788210800988416676535077952247121052646009058837215830351325941868963631366403944091844677150045652171042714605473621721345683990371435590241 = (447232129369704983404526446133259463270975740767448045266207571671922761473532405247175265217605002049519343996392411340128621191650390625 : Int) * 58117388788210800988416676535077952247121052646009058837215830351325941868963631366403944091844677150045652171042714605473621721345683990371435590241 := rfl
  have hBridge19 : (q11EdgeS004G022082P08LogP5 * (q11EdgeS004G022082P08LogY ^ 2)) = q11EdgeS004G022082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P08LogY ^ 2) 5 q11EdgeS004G022082P08LogP5 q11EdgeS004G022082P08LogP6 q11EdgeS004G022082P08LogP5_exact hBridge19
def q11EdgeS004G022082P08LogPositive : QI := ⟨((261895860763 : Rat) / 1099511627776), ((261895860769 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082P08LogPositive_exact : logPos q11EdgeS004G022082P08LogArgument q11EdgeS004G022082P08LogK = q11EdgeS004G022082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082P08LogArgument q11EdgeS004G022082P08LogK q11EdgeS004G022082P08LogDown q11EdgeS004G022082P08LogUp q11EdgeS004G022082P08LogY q11EdgeS004G022082P08LogH0 q11EdgeS004G022082P08LogP6 q11EdgeS004G022082P08LogPositive
    q11EdgeS004G022082P08LogDown_exact q11EdgeS004G022082P08LogUp_exact q11EdgeS004G022082P08LogY_exact q11EdgeS004G022082P08LogH0_exact q11EdgeS004G022082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P08LogDown = N3.frac (1395229620521) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G022082P08LogUp = N3.frac (697614810261) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G022082P08LogY = N3.frac (295717992745) (2494741248297) := rfl
  have hBridge7 : q11EdgeS004G022082P08LogH0 = N3.frac (103203477952370122759317196034143651888586223589011620777902715822764251025893166601195801105206586158740236100014403008544964) (102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539) := rfl
  have hBridge8 : q11EdgeS004G022082P08LogP6 = N3.frac (447232129369704983404526446133259463270975740767448045266207571671922761473532405247175265217605002049519343996392411340128621191650390625) (58117388788210800988416676535077952247121052646009058837215830351325941868963631366403944091844677150045652171042714605473621721345683990371435590241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1395229620521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1395229620520 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2494741248297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2494741248296 rfl
  have hInt15 : (0 : Int) * 2494741248297 ≤ (295717992745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295717992745 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G022082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (295717992745 : Int) * (103203477952370122759317196034143651888586223589011620777902715822764251025893166601195801105206586158740236100014403008544964 : Int) * (256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083 : Int) = (30519125344377755417694521957978635221476746415602286334920526573991995490720434248117496219553944227416562557363646323276405837158286180 : Int) * 2494741248297 * 102718285736134754489182557564931656465099953347924929513686502225988972346009391736364911482180843154798470052201524577420539 := rfl
  have hBridge21 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogH0) = N3.frac (30519125344377755417694521957978635221476746415602286334920526573991995490720434248117496219553944227416562557363646323276405837158286180) (256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (30519125344377755417694521957978635221476746415602286334920526573991995490720434248117496219553944227416562557363646323276405837158286180 : Int) * (256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083 : Int) = (61038250688755510835389043915957270442953492831204572669841053147983990981440868496234992439107888454833125114727292646552811674316572360 : Int) * 1 * 256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogH0)) = N3.frac (61038250688755510835389043915957270442953492831204572669841053147983990981440868496234992439107888454833125114727292646552811674316572360) (256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (58117388788210800988416676535077952247121052646009058837215830351325941868963631366403944091844677150045652171042714605473621721345683990371435590241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (144987847053263085815020861056692439297185331102573294298725939930676260287297586916716719271632787890739842667724569990966776922015505568792523353089765331069577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295717992745 : Int) * (447232129369704983404526446133259463270975740767448045266207571671922761473532405247175265217605002049519343996392411340128621191650390625 : Int) * (144987847053263085815020861056692439297185331102573294298725939930676260287297586916716719271632787890739842667724569990966776922015505568792523353089765331069577 : Int) = (132254587588281319705210096997795855262768998077339201782196802273341722697630421324406575011363166842355471498662330402853211328919323469420166015625 : Int) * 2494741248297 * 58117388788210800988416676535077952247121052646009058837215830351325941868963631366403944091844677150045652171042714605473621721345683990371435590241 := rfl
  have hBridge31 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogP6) = N3.frac (132254587588281319705210096997795855262768998077339201782196802273341722697630421324406575011363166842355471498662330402853211328919323469420166015625) (144987847053263085815020861056692439297185331102573294298725939930676260287297586916716719271632787890739842667724569990966776922015505568792523353089765331069577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2494741248297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (295717992745 : Int) * (295717992745 : Int) * (6223733895954473805400209 : Int) = (87449131233131872635025 : Int) * 2494741248297 * 2494741248297 := rfl
  have hBridge36 : (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) = N3.frac (87449131233131872635025) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G022082P08LogY ^ 2) = (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogY) := pow_two q11EdgeS004G022082P08LogY
  have hBridge38 : (q11EdgeS004G022082P08LogY ^ 2) = N3.frac (87449131233131872635025) (6223733895954473805400209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6223733895954473805400209 - (87449131233131872635025 : Int) * 1) * (6223733895954473805400209 : Int) = (6136284764721341932765184 : Int) * 1 * 6223733895954473805400209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G022082P08LogY ^ 2)) = N3.frac (6136284764721341932765184) (6223733895954473805400209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (144987847053263085815020861056692439297185331102573294298725939930676260287297586916716719271632787890739842667724569990966776922015505568792523353089765331069577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6223733895954473805400209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (142950635714196734071113805834409580504062622075986857518790630674813800658318761413000558866484830451674859665754706907254930888937772665330875037627189666250752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6136284764721341932765184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (132254587588281319705210096997795855262768998077339201782196802273341722697630421324406575011363166842355471498662330402853211328919323469420166015625 : Int) * 6223733895954473805400209 * (142950635714196734071113805834409580504062622075986857518790630674813800658318761413000558866484830451674859665754706907254930888937772665330875037627189666250752 : Int) = (132254587588281319705210096997795855262768998077339201782196802273341722697630421324406575011363166842355471498662330402853211328919323469420166015625 : Int) * 144987847053263085815020861056692439297185331102573294298725939930676260287297586916716719271632787890739842667724569990966776922015505568792523353089765331069577 * (6136284764721341932765184 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogP6) / ((1 : Rat) - (q11EdgeS004G022082P08LogY ^ 2))) = N3.frac (132254587588281319705210096997795855262768998077339201782196802273341722697630421324406575011363166842355471498662330402853211328919323469420166015625) (142950635714196734071113805834409580504062622075986857518790630674813800658318761413000558866484830451674859665754706907254930888937772665330875037627189666250752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (142950635714196734071113805834409580504062622075986857518790630674813800658318761413000558866484830451674859665754706907254930888937772665330875037627189666250752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (132254587588281319705210096997795855262768998077339201782196802273341722697630421324406575011363166842355471498662330402853211328919323469420166015625 : Int) * (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Int) = (132254587588281319705210096997795855262768998077339201782196802273341722697630421324406575011363166842355471498662330402853211328919323469420166015625 : Int) * 1 * 142950635714196734071113805834409580504062622075986857518790630674813800658318761413000558866484830451674859665754706907254930888937772665330875037627189666250752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogP6) / ((1 : Rat) - (q11EdgeS004G022082P08LogY ^ 2)))) = N3.frac (132254587588281319705210096997795855262768998077339201782196802273341722697630421324406575011363166842355471498662330402853211328919323469420166015625) (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G022082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G022082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G022082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G022082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((697614810261 : Int) * 1099511627776 - (1395229620521 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G022082P08LogUp - q11EdgeS004G022082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1395229620521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1395229620521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1395229620521 : Int) = (1 : Int) * 1099511627776 * (1395229620521 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G022082P08LogUp - q11EdgeS004G022082P08LogDown) / q11EdgeS004G022082P08LogDown) = N3.frac (1) (1395229620521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23825105952366122345185634305734930084010437012664476253131771779135633443053126902166759811080805075279143277625784484542488481489628777555145839604531611041792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((61038250688755510835389043915957270442953492831204572669841053147983990981440868496234992439107888454833125114727292646552811674316572360 : Int) * 71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 - (132254587588281319705210096997795855262768998077339201782196802273341722697630421324406575011363166842355471498662330402853211328919323469420166015625 : Int) * 256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083) * (23825105952366122345185634305734930084010437012664476253131771779135633443053126902166759811080805075279143277625784484542488481489628777555145839604531611041792 : Int) = (5674971026723375697844321770260182373836474752658747597197048122574697798027221221100554857251377616951645018218957109641194258608918627966345994812927393520765 : Int) * 256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083 * 71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogP6) / ((1 : Rat) - (q11EdgeS004G022082P08LogY ^ 2))))) = N3.frac (5674971026723375697844321770260182373836474752658747597197048122574697798027221221100554857251377616951645018218957109641194258608918627966345994812927393520765) (23825105952366122345185634305734930084010437012664476253131771779135633443053126902166759811080805075279143277625784484542488481489628777555145839604531611041792) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G022082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23825105952366122345185634305734930084010437012664476253131771779135633443053126902166759811080805075279143277625784484542488481489628777555145839604531611041792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (23825105952366122345185634305734930084010437012664476253131771779135633443053126902166759811080805075279143277625784484542488481489628777555145839604531611041792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5674971026723375697844321770260182373836474752658747597197048122574697798027221221100554857251377616951645018218957109641194258608918627966345994812927393520765 : Int) * 1 + (0 : Int) * 23825105952366122345185634305734930084010437012664476253131771779135633443053126902166759811080805075279143277625784484542488481489628777555145839604531611041792) * (23825105952366122345185634305734930084010437012664476253131771779135633443053126902166759811080805075279143277625784484542488481489628777555145839604531611041792 : Int) = (5674971026723375697844321770260182373836474752658747597197048122574697798027221221100554857251377616951645018218957109641194258608918627966345994812927393520765 : Int) * 23825105952366122345185634305734930084010437012664476253131771779135633443053126902166759811080805075279143277625784484542488481489628777555145839604531611041792 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogP6) / ((1 : Rat) - (q11EdgeS004G022082P08LogY ^ 2))))) + ((q11EdgeS004G022082P08LogK : Rat) * L2.lo)) = N3.frac (5674971026723375697844321770260182373836474752658747597197048122574697798027221221100554857251377616951645018218957109641194258608918627966345994812927393520765) (23825105952366122345185634305734930084010437012664476253131771779135633443053126902166759811080805075279143277625784484542488481489628777555145839604531611041792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((61038250688755510835389043915957270442953492831204572669841053147983990981440868496234992439107888454833125114727292646552811674316572360 : Int) * 71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 + (132254587588281319705210096997795855262768998077339201782196802273341722697630421324406575011363166842355471498662330402853211328919323469420166015625 : Int) * 256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083) * (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Int) = (17024913080434636268709527950190967315505015968501780787745822771288486998628347108696925414402946000877661388341582271920907436632462306556876631377622512593545 : Int) * 256255544380292746974148918242656661281235428030078703009620001709583398065839682546864675600165745123901902783495002177280640885186572083 * 71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogP6) / ((1 : Rat) - (q11EdgeS004G022082P08LogY ^ 2))))) = N3.frac (17024913080434636268709527950190967315505015968501780787745822771288486998628347108696925414402946000877661388341582271920907436632462306556876631377622512593545) (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1395229620521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((17024913080434636268709527950190967315505015968501780787745822771288486998628347108696925414402946000877661388341582271920907436632462306556876631377622512593545 : Int) * 1395229620521 + (1 : Int) * 71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376) * (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Int) = (17024913080485864623387382620627504220175781962502511813054483122531304845585967462301688461562465687582085466188232692999820944841608215935939174176974674225801 : Int) * 71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 * 1395229620521 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogP6) / ((1 : Rat) - (q11EdgeS004G022082P08LogY ^ 2))))) + ((q11EdgeS004G022082P08LogUp - q11EdgeS004G022082P08LogDown) / q11EdgeS004G022082P08LogDown)) = N3.frac (17024913080485864623387382620627504220175781962502511813054483122531304845585967462301688461562465687582085466188232692999820944841608215935939174176974674225801) (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G022082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((17024913080485864623387382620627504220175781962502511813054483122531304845585967462301688461562465687582085466188232692999820944841608215935939174176974674225801 : Int) * 1 + (0 : Int) * 71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376) * (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Int) = (17024913080485864623387382620627504220175781962502511813054483122531304845585967462301688461562465687582085466188232692999820944841608215935939174176974674225801 : Int) * 71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogP6) / ((1 : Rat) - (q11EdgeS004G022082P08LogY ^ 2))))) + ((q11EdgeS004G022082P08LogUp - q11EdgeS004G022082P08LogDown) / q11EdgeS004G022082P08LogDown)) + ((q11EdgeS004G022082P08LogK : Rat) * L2.hi)) = N3.frac (17024913080485864623387382620627504220175781962502511813054483122531304845585967462301688461562465687582085466188232692999820944841608215935939174176974674225801) (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (23825105952366122345185634305734930084010437012664476253131771779135633443053126902166759811080805075279143277625784484542488481489628777555145839604531611041792 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (261895860763 : Int) * 23825105952366122345185634305734930084010437012664476253131771779135633443053126902166759811080805075279143277625784484542488481489628777555145839604531611041792 ≤ (5674971026723375697844321770260182373836474752658747597197048122574697798027221221100554857251377616951645018218957109641194258608918627966345994812927393520765 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9656321093450258334895607228028804829789214013136711714312103366544873588686218783562810295704783867836801420332313481978500871265266940352709268484009800761344 rfl
  have hInt114 : (5674971026723375697844321770260182373836474752658747597197048122574697798027221221100554857251377616951645018218957109641194258608918627966345994812927393520765 : Int) * 1099511627776 < ((261895860763 : Int)+1) * 23825105952366122345185634305734930084010437012664476253131771779135633443053126902166759811080805075279143277625784484542488481489628777555145839604531611041792 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14168784858915864010290027077706125254221222999527764538819668412590759854366908118603949515376021207442341857293471002563987610224361837202436571120521810280447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogP6) / ((1 : Rat) - (q11EdgeS004G022082P08LogY ^ 2))))) + ((q11EdgeS004G022082P08LogK : Rat) * L2.lo))) = N3.frac (261895860763) 1099511627776 := root129_rdn_cert (261895860763 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((261895860769 : Int)-1) * 71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 < (17024913080485864623387382620627504220175781962502511813054483122531304845585967462301688461562465687582085466188232692999820944841608215935939174176974674225801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18749459395062712480721060093147661661967981590681267151741741519524873028398740964234327679563060831158669385350572953980269309614229985641996195370102903799807 rfl
  have hInt118 : (17024913080485864623387382620627504220175781962502511813054483122531304845585967462301688461562465687582085466188232692999820944841608215935939174176974674225801 : Int) * 1099511627776 ≤ (261895860769 : Int) * 71475317857098367035556902917204790252031311037993428759395315337406900329159380706500279433242415225837429832877353453627465444468886332665437518813594833125376 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52725858462035654554835842824057128590063329447312161607653573817882027300760639742265951753679354394678760447526780499647196134854656347023441323443491929325568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogP6) / ((1 : Rat) - (q11EdgeS004G022082P08LogY ^ 2))))) + ((q11EdgeS004G022082P08LogUp - q11EdgeS004G022082P08LogDown) / q11EdgeS004G022082P08LogDown)) + ((q11EdgeS004G022082P08LogK : Rat) * L2.hi))) = N3.frac (261895860769) 1099511627776 := root129_rup_cert (261895860769 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G022082P08LogPositive.lo = N3.frac (261895860763) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G022082P08LogPositive.hi = N3.frac (261895860769) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (261895860763 : Int) * 1099511627776 = (261895860763 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogP6) / ((1 : Rat) - (q11EdgeS004G022082P08LogY ^ 2))))) + ((q11EdgeS004G022082P08LogK : Rat) * L2.lo))) = q11EdgeS004G022082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (261895860769 : Int) * 1099511627776 = (261895860769 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P08LogY * q11EdgeS004G022082P08LogP6) / ((1 : Rat) - (q11EdgeS004G022082P08LogY ^ 2))))) + ((q11EdgeS004G022082P08LogUp - q11EdgeS004G022082P08LogDown) / q11EdgeS004G022082P08LogDown)) + ((q11EdgeS004G022082P08LogK : Rat) * L2.hi))) = q11EdgeS004G022082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G022082P08LogValue : QI := ⟨((261895860763 : Rat) / 1099511627776), ((261895860769 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082P08LogValue_exact : logI q11EdgeS004G022082P08LogArgument = q11EdgeS004G022082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082P08LogArgument q11EdgeS004G022082P08LogK q11EdgeS004G022082P08LogPositive q11EdgeS004G022082P08LogValue q11EdgeS004G022082P08LogK_exact q11EdgeS004G022082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P08LogArgument = N3.frac (42893126236170114164210611040180896249881361) (33801956577382884354898591649445684025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt7 : (0 : Int) * 33801956577382884354898591649445684025000000 < (42893126236170114164210611040180896249881361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42893126236170114164210611040180896249881360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P08LogPositive.lo = N3.frac (261895860763) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G022082P08LogPositive.hi = N3.frac (261895860769) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G022082P08LogValue.lo = N3.frac (261895860763) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G022082P08LogValue.hi = N3.frac (261895860769) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (261895860763 : Int) * 1099511627776 = (261895860763 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G022082P08LogPositive.lo = q11EdgeS004G022082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (261895860769 : Int) * 1099511627776 = (261895860769 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G022082P08LogPositive.hi = q11EdgeS004G022082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082P08AtanMagnitude : Rat := ((4642314197229323674519 : Rat) / 4619745136950000000000)
def q11EdgeS004G022082P08AtanReduced : Rat := ((4619745136950000000000 : Rat) / 4642314197229323674519)
def q11EdgeS004G022082P08AtanRatio : Rat := ((4552037956112028976443 : Rat) / 32428492199767294698076)
def q11EdgeS004G022082P08AtanDown : Rat := ((77170079817 : Rat) / 549755813888)
def q11EdgeS004G022082P08AtanUp : Rat := ((154340159635 : Rat) / 1099511627776)
def q11EdgeS004G022082P08AtanIndex : Nat := 3
theorem q11EdgeS004G022082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082P08AtanArgument = q11EdgeS004G022082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082P08AtanArgument = N3.frac (4642314197229323674519) (4619745136950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (0 : Int) * 4619745136950000000000 ≤ (4642314197229323674519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4642314197229323674519 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082P08AtanMagnitude = N3.frac (4642314197229323674519) (4619745136950000000000) := rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4642314197229323674519 : Int) * 4619745136950000000000 = (4642314197229323674519 : Int) * 4619745136950000000000 := rfl
  have hBridge11 : q11EdgeS004G022082P08AtanArgument = q11EdgeS004G022082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082P08AtanMagnitude = q11EdgeS004G022082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G022082P08AtanMagnitude = N3.frac (4642314197229323674519) (4619745136950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (1 : Int) * 4619745136950000000000 < (4642314197229323674519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22569060279323674518 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4642314197229323674519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4642314197229323674519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4619745136950000000000 * (4642314197229323674519 : Int) = (4619745136950000000000 : Int) * 1 * (4642314197229323674519 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082P08AtanMagnitude) = N3.frac (4619745136950000000000) (4642314197229323674519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082P08AtanReduced = N3.frac (4619745136950000000000) (4642314197229323674519) := rfl
  have hInt14 : (4642314197229323674519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4642314197229323674519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4619745136950000000000 : Int) * 4642314197229323674519 = (4619745136950000000000 : Int) * 4642314197229323674519 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082P08AtanMagnitude) = q11EdgeS004G022082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082P08AtanIndex_exact : atIdx q11EdgeS004G022082P08AtanReduced = q11EdgeS004G022082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G022082P08AtanReduced = N3.frac (4619745136950000000000) (4642314197229323674519) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4642314197229323674519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4642314197229323674518 rfl
  have hInt12 : (1 : Int) * 4642314197229323674519 ≤ (4619745136950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32315646898370676325481 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4642314197229323674519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4642314197229323674518 rfl
  have hInt24 : (3 : Int) * 4642314197229323674519 ≤ (4619745136950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23031018503912028976443 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (4642314197229323674519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4642314197229323674518 rfl
  have hInt36 : (5 : Int) * 4642314197229323674519 ≤ (4619745136950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13746390109453381627405 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G022082P08AtanIndex]
theorem q11EdgeS004G022082P08AtanRatio_exact : (q11EdgeS004G022082P08AtanReduced - (q11EdgeS004G022082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082P08AtanReduced * ((q11EdgeS004G022082P08AtanIndex : Rat) / 4)) = q11EdgeS004G022082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G022082P08AtanReduced = N3.frac (4619745136950000000000) (4642314197229323674519) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G022082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G022082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G022082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4642314197229323674519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18569256788917294698076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4619745136950000000000 : Int) * 4 - (3 : Int) * 4642314197229323674519) * (18569256788917294698076 : Int) = (4552037956112028976443 : Int) * 4642314197229323674519 * 4 := rfl
  have hBridge16 : (q11EdgeS004G022082P08AtanReduced - ((q11EdgeS004G022082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (4552037956112028976443) (18569256788917294698076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4642314197229323674519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4642314197229323674519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4619745136950000000000 : Int) * (3 : Int) * (4642314197229323674519 : Int) = (3464808852712500000000 : Int) * 4642314197229323674519 * 4 := rfl
  have hBridge22 : (q11EdgeS004G022082P08AtanReduced * ((q11EdgeS004G022082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3464808852712500000000) (4642314197229323674519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4642314197229323674519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4642314197229323674519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4642314197229323674519 + (3464808852712500000000 : Int) * 1) * (4642314197229323674519 : Int) = (8107123049941823674519 : Int) * 1 * 4642314197229323674519 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082P08AtanReduced * ((q11EdgeS004G022082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8107123049941823674519) (4642314197229323674519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18569256788917294698076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4642314197229323674519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32428492199767294698076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8107123049941823674519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4552037956112028976443 : Int) * 4642314197229323674519 * (32428492199767294698076 : Int) = (4552037956112028976443 : Int) * 18569256788917294698076 * (8107123049941823674519 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P08AtanReduced - ((q11EdgeS004G022082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P08AtanReduced * ((q11EdgeS004G022082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4552037956112028976443) (32428492199767294698076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082P08AtanRatio = N3.frac (4552037956112028976443) (32428492199767294698076) := rfl
  have hInt35 : (32428492199767294698076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32428492199767294698076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4552037956112028976443 : Int) * 32428492199767294698076 = (4552037956112028976443 : Int) * 32428492199767294698076 := rfl
  have hBridge38 : ((q11EdgeS004G022082P08AtanReduced - ((q11EdgeS004G022082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P08AtanReduced * ((q11EdgeS004G022082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082P08AtanDown_exact : rdn q11EdgeS004G022082P08AtanRatio = q11EdgeS004G022082P08AtanDown := by
  have hBridge1 : q11EdgeS004G022082P08AtanRatio = N3.frac (4552037956112028976443) (32428492199767294698076) := rfl
  have hInt2 : 0 < (32428492199767294698076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (154340159634 : Int) * 32428492199767294698076 ≤ (4552037956112028976443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20864946749550415816584 rfl
  have hInt4 : (4552037956112028976443 : Int) * 1099511627776 < ((154340159634 : Int)+1) * 32428492199767294698076 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11563545450216878881491 rfl
  have hBridge5 : (rdn q11EdgeS004G022082P08AtanRatio) = N3.frac (154340159634) 1099511627776 := root129_rdn_cert (154340159634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (154340159634 : Int) * 549755813888 = (77170079817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082P08AtanRatio) = q11EdgeS004G022082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082P08AtanUp_exact : rup q11EdgeS004G022082P08AtanRatio = q11EdgeS004G022082P08AtanUp := by
  have hBridge1 : q11EdgeS004G022082P08AtanRatio = N3.frac (4552037956112028976443) (32428492199767294698076) := rfl
  have hInt2 : 0 < (32428492199767294698076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((154340159635 : Int)-1) * 32428492199767294698076 < (4552037956112028976443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20864946749550415816583 rfl
  have hInt4 : (4552037956112028976443 : Int) * 1099511627776 ≤ (154340159635 : Int) * 32428492199767294698076 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11563545450216878881492 rfl
  have hBridge5 : (rup q11EdgeS004G022082P08AtanRatio) = N3.frac (154340159635) 1099511627776 := root129_rup_cert (154340159635 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P08AtanUp = N3.frac (154340159635) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (154340159635 : Int) * 1099511627776 = (154340159635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082P08AtanRatio) = q11EdgeS004G022082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082P08AtanH0 : Rat := ((964563075680552885630114815884994690194413130817265156084947611451749434579819155004350802836591223832163328570183632813 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G022082P08AtanH1 : Rat := ((3174872989708396764051559781823286131320996247752455716951310589547378996451793585376261533141929 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G022082P08AtanH2 : Rat := ((2096270491334283453093503523462862339718563591792357857837354060357354893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G022082P08AtanH3 : Rat := ((989631867356411551599653597755822211157939937895 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G022082P08AtanH4 : Rat := ((3270949012969570873660583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G022082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P08AtanP1 : Rat := ((5955221218962150753489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G022082P08AtanP2 : Rat := ((35464659766777044689110494731643450445673121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G022082P08AtanP3 : Rat := ((211199894366383937124760588329056580364032437169077604229944269169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G022082P08AtanP4 : Rat := ((1257742092373254425801165680124215713565940862139310293535435729713687840039430781880641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G022082P08AtanP5 : Rat := ((7490132396483058234115266693424825894662942764267877331542586763878160143097365450428798456897857146612306449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G022082P08AtanP6 : Rat := ((44605395380371733502341391443989293870209471504616224244950052046835497772532876879765845999184641651687737928125549075665523950561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G022082P08AtanH6_exact : hsum (-q11EdgeS004G022082P08AtanDown ^ 2) 6 0 = q11EdgeS004G022082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge8 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (-5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082P08AtanH5_exact : hsum (-q11EdgeS004G022082P08AtanDown ^ 2) 5 1 = q11EdgeS004G022082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge8 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (-5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5955221218962150753489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH6)) = q11EdgeS004G022082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P08AtanDown ^ 2) 5 0 q11EdgeS004G022082P08AtanH6 q11EdgeS004G022082P08AtanH5 q11EdgeS004G022082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1efd6433472a90d0 : q11EdgeS004G022082P08AtanH4 = N3.frac (3270949012969570873660583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanH4_exact : hsum (-q11EdgeS004G022082P08AtanDown ^ 2) 4 2 = q11EdgeS004G022082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge8 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (-5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P08AtanH4 = N3.frac (3270949012969570873660583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1efd6433472a90d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5955221218962150753489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-5955221218962150753489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH5) = N3.frac (-5955221218962150753489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-5955221218962150753489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3270949012969570873660583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH5)) = N3.frac (3270949012969570873660583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3270949012969570873660583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3270949012969570873660583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH5)) = q11EdgeS004G022082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P08AtanDown ^ 2) 4 1 q11EdgeS004G022082P08AtanH5 q11EdgeS004G022082P08AtanH4 q11EdgeS004G022082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f31ee8453a1f506c : q11EdgeS004G022082P08AtanH3 = N3.frac (989631867356411551599653597755822211157939937895) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanH3_exact : hsum (-q11EdgeS004G022082P08AtanDown ^ 2) 3 3 = q11EdgeS004G022082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge8 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (-5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P08AtanH3 = N3.frac (989631867356411551599653597755822211157939937895) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f31ee8453a1f506c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P08AtanH4 = N3.frac (3270949012969570873660583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1efd6433472a90d0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5955221218962150753489 : Int) * (3270949012969570873660583 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-2164358329797743523625674962374623550787669343 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH4) = N3.frac (-2164358329797743523625674962374623550787669343) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-2164358329797743523625674962374623550787669343 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (989631867356411551599653597755822211157939937895 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH4)) = N3.frac (989631867356411551599653597755822211157939937895) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (989631867356411551599653597755822211157939937895 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (989631867356411551599653597755822211157939937895 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH4)) = q11EdgeS004G022082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P08AtanDown ^ 2) 3 2 q11EdgeS004G022082P08AtanH4 q11EdgeS004G022082P08AtanH3 q11EdgeS004G022082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b2d4d134fdd2cd3a : q11EdgeS004G022082P08AtanH2 = N3.frac (2096270491334283453093503523462862339718563591792357857837354060357354893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanH2_exact : hsum (-q11EdgeS004G022082P08AtanDown ^ 2) 2 4 = q11EdgeS004G022082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge8 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (-5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P08AtanH2 = N3.frac (2096270491334283453093503523462862339718563591792357857837354060357354893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b2d4d134fdd2cd3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P08AtanH3 = N3.frac (989631867356411551599653597755822211157939937895) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f31ee8453a1f506c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5955221218962150753489 : Int) * (989631867356411551599653597755822211157939937895 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-5893476695442038687280256423692299927275594327224240230540680114565655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH3) = N3.frac (-5893476695442038687280256423692299927275594327224240230540680114565655) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-5893476695442038687280256423692299927275594327224240230540680114565655 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2096270491334283453093503523462862339718563591792357857837354060357354893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH3)) = N3.frac (2096270491334283453093503523462862339718563591792357857837354060357354893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2096270491334283453093503523462862339718563591792357857837354060357354893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2096270491334283453093503523462862339718563591792357857837354060357354893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH3)) = q11EdgeS004G022082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P08AtanDown ^ 2) 2 3 q11EdgeS004G022082P08AtanH3 q11EdgeS004G022082P08AtanH2 q11EdgeS004G022082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34f4518531890c57 : q11EdgeS004G022082P08AtanH1 = N3.frac (3174872989708396764051559781823286131320996247752455716951310589547378996451793585376261533141929) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanH1_exact : hsum (-q11EdgeS004G022082P08AtanDown ^ 2) 1 5 = q11EdgeS004G022082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge8 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (-5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P08AtanH1 = N3.frac (3174872989708396764051559781823286131320996247752455716951310589547378996451793585376261533141929) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34f4518531890c57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P08AtanH2 = N3.frac (2096270491334283453093503523462862339718563591792357857837354060357354893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b2d4d134fdd2cd3a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5955221218962150753489 : Int) * (2096270491334283453093503523462862339718563591792357857837354060357354893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-12483754510678138183442776990255617843575783440993037617285817822168712674332622268902930971677 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH2) = N3.frac (-12483754510678138183442776990255617843575783440993037617285817822168712674332622268902930971677) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-12483754510678138183442776990255617843575783440993037617285817822168712674332622268902930971677 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3174872989708396764051559781823286131320996247752455716951310589547378996451793585376261533141929 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH2)) = N3.frac (3174872989708396764051559781823286131320996247752455716951310589547378996451793585376261533141929) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3174872989708396764051559781823286131320996247752455716951310589547378996451793585376261533141929 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3174872989708396764051559781823286131320996247752455716951310589547378996451793585376261533141929 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH2)) = q11EdgeS004G022082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P08AtanDown ^ 2) 1 4 q11EdgeS004G022082P08AtanH2 q11EdgeS004G022082P08AtanH1 q11EdgeS004G022082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43bb799ef0388ba2 : q11EdgeS004G022082P08AtanH0 = N3.frac (964563075680552885630114815884994690194413130817265156084947611451749434579819155004350802836591223832163328570183632813) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanH0_exact : hsum (-q11EdgeS004G022082P08AtanDown ^ 2) 0 6 = q11EdgeS004G022082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge8 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (-5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P08AtanH0 = N3.frac (964563075680552885630114815884994690194413130817265156084947611451749434579819155004350802836591223832163328570183632813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_43bb799ef0388ba2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P08AtanH1 = N3.frac (3174872989708396764051559781823286131320996247752455716951310589547378996451793585376261533141929) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34f4518531890c57
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5955221218962150753489 : Int) * (3174872989708396764051559781823286131320996247752455716951310589547378996451793585376261533141929 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-6302356998607082160440732182543953962751644807003449813298338028865149869872114460896717683773097557311985110976313427 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH1) = N3.frac (-6302356998607082160440732182543953962751644807003449813298338028865149869872114460896717683773097557311985110976313427) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-6302356998607082160440732182543953962751644807003449813298338028865149869872114460896717683773097557311985110976313427 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (964563075680552885630114815884994690194413130817265156084947611451749434579819155004350802836591223832163328570183632813 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH1)) = N3.frac (964563075680552885630114815884994690194413130817265156084947611451749434579819155004350802836591223832163328570183632813) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (964563075680552885630114815884994690194413130817265156084947611451749434579819155004350802836591223832163328570183632813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (964563075680552885630114815884994690194413130817265156084947611451749434579819155004350802836591223832163328570183632813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P08AtanDown ^ 2)) * q11EdgeS004G022082P08AtanH1)) = q11EdgeS004G022082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P08AtanDown ^ 2) 0 5 q11EdgeS004G022082P08AtanH1 q11EdgeS004G022082P08AtanH0 q11EdgeS004G022082P08AtanH1_exact hBridge33
theorem q11EdgeS004G022082P08AtanP0_exact : (q11EdgeS004G022082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G022082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a131bd92fbc811d0 : q11EdgeS004G022082P08AtanP1 = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanP1_exact : (q11EdgeS004G022082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G022082P08AtanP1 = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a131bd92fbc811d0
  have hBridge2 : q11EdgeS004G022082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge10 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5955221218962150753489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P08AtanP0 * (q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5955221218962150753489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (5955221218962150753489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P08AtanP0 * (q11EdgeS004G022082P08AtanDown ^ 2)) = q11EdgeS004G022082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P08AtanDown ^ 2) 0 q11EdgeS004G022082P08AtanP0 q11EdgeS004G022082P08AtanP1 q11EdgeS004G022082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_62d2fe961b2782ec : q11EdgeS004G022082P08AtanP2 = N3.frac (35464659766777044689110494731643450445673121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanP2_exact : (q11EdgeS004G022082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G022082P08AtanP2 = N3.frac (35464659766777044689110494731643450445673121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_62d2fe961b2782ec
  have hBridge2 : q11EdgeS004G022082P08AtanP1 = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a131bd92fbc811d0
  have hBridge3 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge10 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5955221218962150753489 : Int) * (5955221218962150753489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (35464659766777044689110494731643450445673121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P08AtanP1 * (q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (35464659766777044689110494731643450445673121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35464659766777044689110494731643450445673121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (35464659766777044689110494731643450445673121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P08AtanP1 * (q11EdgeS004G022082P08AtanDown ^ 2)) = q11EdgeS004G022082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P08AtanDown ^ 2) 1 q11EdgeS004G022082P08AtanP1 q11EdgeS004G022082P08AtanP2 q11EdgeS004G022082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_751fbf6e9b6a420a : q11EdgeS004G022082P08AtanP3 = N3.frac (211199894366383937124760588329056580364032437169077604229944269169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanP3_exact : (q11EdgeS004G022082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G022082P08AtanP3 = N3.frac (211199894366383937124760588329056580364032437169077604229944269169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_751fbf6e9b6a420a
  have hBridge2 : q11EdgeS004G022082P08AtanP2 = N3.frac (35464659766777044689110494731643450445673121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_62d2fe961b2782ec
  have hBridge3 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge10 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35464659766777044689110494731643450445673121 : Int) * (5955221218962150753489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (211199894366383937124760588329056580364032437169077604229944269169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P08AtanP2 * (q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (211199894366383937124760588329056580364032437169077604229944269169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (211199894366383937124760588329056580364032437169077604229944269169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (211199894366383937124760588329056580364032437169077604229944269169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P08AtanP2 * (q11EdgeS004G022082P08AtanDown ^ 2)) = q11EdgeS004G022082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P08AtanDown ^ 2) 2 q11EdgeS004G022082P08AtanP2 q11EdgeS004G022082P08AtanP3 q11EdgeS004G022082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_19ae6b6d57b781a8 : q11EdgeS004G022082P08AtanP4 = N3.frac (1257742092373254425801165680124215713565940862139310293535435729713687840039430781880641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanP4_exact : (q11EdgeS004G022082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G022082P08AtanP4 = N3.frac (1257742092373254425801165680124215713565940862139310293535435729713687840039430781880641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_19ae6b6d57b781a8
  have hBridge2 : q11EdgeS004G022082P08AtanP3 = N3.frac (211199894366383937124760588329056580364032437169077604229944269169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_751fbf6e9b6a420a
  have hBridge3 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge10 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (211199894366383937124760588329056580364032437169077604229944269169 : Int) * (5955221218962150753489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1257742092373254425801165680124215713565940862139310293535435729713687840039430781880641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P08AtanP3 * (q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (1257742092373254425801165680124215713565940862139310293535435729713687840039430781880641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1257742092373254425801165680124215713565940862139310293535435729713687840039430781880641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1257742092373254425801165680124215713565940862139310293535435729713687840039430781880641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P08AtanP3 * (q11EdgeS004G022082P08AtanDown ^ 2)) = q11EdgeS004G022082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P08AtanDown ^ 2) 3 q11EdgeS004G022082P08AtanP3 q11EdgeS004G022082P08AtanP4 q11EdgeS004G022082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bdfeec7aaf71200e : q11EdgeS004G022082P08AtanP5 = N3.frac (7490132396483058234115266693424825894662942764267877331542586763878160143097365450428798456897857146612306449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanP5_exact : (q11EdgeS004G022082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G022082P08AtanP5 = N3.frac (7490132396483058234115266693424825894662942764267877331542586763878160143097365450428798456897857146612306449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bdfeec7aaf71200e
  have hBridge2 : q11EdgeS004G022082P08AtanP4 = N3.frac (1257742092373254425801165680124215713565940862139310293535435729713687840039430781880641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_19ae6b6d57b781a8
  have hBridge3 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge10 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1257742092373254425801165680124215713565940862139310293535435729713687840039430781880641 : Int) * (5955221218962150753489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7490132396483058234115266693424825894662942764267877331542586763878160143097365450428798456897857146612306449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P08AtanP4 * (q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (7490132396483058234115266693424825894662942764267877331542586763878160143097365450428798456897857146612306449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7490132396483058234115266693424825894662942764267877331542586763878160143097365450428798456897857146612306449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7490132396483058234115266693424825894662942764267877331542586763878160143097365450428798456897857146612306449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P08AtanP4 * (q11EdgeS004G022082P08AtanDown ^ 2)) = q11EdgeS004G022082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P08AtanDown ^ 2) 4 q11EdgeS004G022082P08AtanP4 q11EdgeS004G022082P08AtanP5 q11EdgeS004G022082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c118875634d0da49 : q11EdgeS004G022082P08AtanP6 = N3.frac (44605395380371733502341391443989293870209471504616224244950052046835497772532876879765845999184641651687737928125549075665523950561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanP6_exact : (q11EdgeS004G022082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G022082P08AtanP6 = N3.frac (44605395380371733502341391443989293870209471504616224244950052046835497772532876879765845999184641651687737928125549075665523950561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c118875634d0da49
  have hBridge2 : q11EdgeS004G022082P08AtanP5 = N3.frac (7490132396483058234115266693424825894662942764267877331542586763878160143097365450428798456897857146612306449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bdfeec7aaf71200e
  have hBridge3 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77170079817 : Int) * (77170079817 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5955221218962150753489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P08AtanDown ^ 2) = (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanDown) := pow_two q11EdgeS004G022082P08AtanDown
  have hBridge10 : (q11EdgeS004G022082P08AtanDown ^ 2) = N3.frac (5955221218962150753489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7490132396483058234115266693424825894662942764267877331542586763878160143097365450428798456897857146612306449 : Int) * (5955221218962150753489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (44605395380371733502341391443989293870209471504616224244950052046835497772532876879765845999184641651687737928125549075665523950561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P08AtanP5 * (q11EdgeS004G022082P08AtanDown ^ 2)) = N3.frac (44605395380371733502341391443989293870209471504616224244950052046835497772532876879765845999184641651687737928125549075665523950561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44605395380371733502341391443989293870209471504616224244950052046835497772532876879765845999184641651687737928125549075665523950561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (44605395380371733502341391443989293870209471504616224244950052046835497772532876879765845999184641651687737928125549075665523950561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P08AtanP5 * (q11EdgeS004G022082P08AtanDown ^ 2)) = q11EdgeS004G022082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P08AtanDown ^ 2) 5 q11EdgeS004G022082P08AtanP5 q11EdgeS004G022082P08AtanP6 q11EdgeS004G022082P08AtanP5_exact hBridge19
def q11EdgeS004G022082P08AtanSeries : QI := ⟨((292457387575066138632034013426762012478316936140058732573489318784399387618247968096148087478933327155429806258678778033153937125787903376155432075342606167 : Rat) / (5005 * 2 ^ 507)), ((292457387579623903581321446536770673863938747590701579182638920257280335473892904927374476937592148104662136571493276738576799725831335880052977494355120297 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G022082P08AtanShifted : QI := ⟨((156585790055323854708433630958511249948019870584339541937345470795422284605766333198374492795370732703867754178042266297738725303838290706603669411570408273612034856520103 : Rat) / (477313995361328125 * 2 ^ 507)), ((156585790055758517045868828604561821934526052425047175883766681182962908926977147923609811610028660374925717402907432575114900864347296499964273732310733261806088924886617 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G022082P08AtanPositive : QI := ⟨((157560436323100219526030159946129888907073242468777782854945644211359697873488098015634518192758440204049391456655462043079397305408184394771834286062407799167827629640103 : Rat) / (477313995361328125 * 2 ^ 507)), ((157560436323534881864465316087817679525135577534132763832424245555958765753742117898177036082795115198544291132453926068657488628493999157578308502372322410911192567182937 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G022082P08AtanValue : QI := ⟨((866233611547 : Rat) / 1099511627776), ((866233611551 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c6560c602f2c7e13 : q11EdgeS004G022082P08AtanSeries.lo = N3.frac (292457387575066138632034013426762012478316936140058732573489318784399387618247968096148087478933327155429806258678778033153937125787903376155432075342606167) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_398d9e65d5be2eea : q11EdgeS004G022082P08AtanSeries.hi = N3.frac (292457387579623903581321446536770673863938747590701579182638920257280335473892904927374476937592148104662136571493276738576799725831335880052977494355120297) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanSeries_exact : atser q11EdgeS004G022082P08AtanRatio = q11EdgeS004G022082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082P08AtanRatio q11EdgeS004G022082P08AtanDown q11EdgeS004G022082P08AtanUp q11EdgeS004G022082P08AtanH0 q11EdgeS004G022082P08AtanP6 q11EdgeS004G022082P08AtanSeries
    q11EdgeS004G022082P08AtanDown_exact q11EdgeS004G022082P08AtanUp_exact q11EdgeS004G022082P08AtanH0_exact q11EdgeS004G022082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P08AtanDown = N3.frac (77170079817) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G022082P08AtanUp = N3.frac (154340159635) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082P08AtanH0 = N3.frac (964563075680552885630114815884994690194413130817265156084947611451749434579819155004350802836591223832163328570183632813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_43bb799ef0388ba2
  have hBridge7 : q11EdgeS004G022082P08AtanP6 = N3.frac (44605395380371733502341391443989293870209471504616224244950052046835497772532876879765845999184641651687737928125549075665523950561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c118875634d0da49
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (77170079817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77170079817 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G022082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (77170079817 : Int) * (964563075680552885630114815884994690194413130817265156084947611451749434579819155004350802836591223832163328570183632813 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (74435409538799277778765632680719299734924048552641214536728370407995007110809264049111246437167774751329756677541467430526230235221 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanH0) = N3.frac (74435409538799277778765632680719299734924048552641214536728370407995007110809264049111246437167774751329756677541467430526230235221) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (77170079817 : Int) * (44605395380371733502341391443989293870209471504616224244950052046835497772532876879765845999184641651687737928125549075665523950561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3442201921772129749506338134115494692857533754520621108935966075632599585375287819068164248027608913181285448673626831366059055659917531927337 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanP6) = N3.frac (3442201921772129749506338134115494692857533754520621108935966075632599585375287819068164248027608913181285448673626831366059055659917531927337) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3442201921772129749506338134115494692857533754520621108935966075632599585375287819068164248027608913181285448673626831366059055659917531927337 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3442201921772129749506338134115494692857533754520621108935966075632599585375287819068164248027608913181285448673626831366059055659917531927337 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanP6) / (13 : Rat)) = N3.frac (3442201921772129749506338134115494692857533754520621108935966075632599585375287819068164248027608913181285448673626831366059055659917531927337) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((74435409538799277778765632680719299734924048552641214536728370407995007110809264049111246437167774751329756677541467430526230235221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3442201921772129749506338134115494692857533754520621108935966075632599585375287819068164248027608913181285448673626831366059055659917531927337 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (292457387575066138632034013426762012478316936140058732573489318784399387618247968096148087478933327155429806258678778033153937125787903376155432075342606167 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanH0) - ((q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanP6) / (13 : Rat))) = N3.frac (292457387575066138632034013426762012478316936140058732573489318784399387618247968096148087478933327155429806258678778033153937125787903376155432075342606167) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((74435409538799277778765632680719299734924048552641214536728370407995007110809264049111246437167774751329756677541467430526230235221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3442201921772129749506338134115494692857533754520621108935966075632599585375287819068164248027608913181285448673626831366059055659917531927337 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (292457387577716634111798553333881892841585867053559033564470197038280081496485069776887059099615813626411065121828367828632629785939768849013568574926655657 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanH0) + ((q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanP6) / (13 : Rat))) = N3.frac (292457387577716634111798553333881892841585867053559033564470197038280081496485069776887059099615813626411065121828367828632629785939768849013568574926655657) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((154340159635 : Int) * 549755813888 - (77170079817 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G022082P08AtanUp - q11EdgeS004G022082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((292457387577716634111798553333881892841585867053559033564470197038280081496485069776887059099615813626411065121828367828632629785939768849013568574926655657 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (292457387579623903581321446536770673863938747590701579182638920257280335473892904927374476937592148104662136571493276738576799725831335880052977494355120297 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanH0) + ((q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P08AtanUp - q11EdgeS004G022082P08AtanDown)) = N3.frac (292457387579623903581321446536770673863938747590701579182638920257280335473892904927374476937592148104662136571493276738576799725831335880052977494355120297) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G022082P08AtanSeries.lo = N3.frac (292457387575066138632034013426762012478316936140058732573489318784399387618247968096148087478933327155429806258678778033153937125787903376155432075342606167) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6560c602f2c7e13
  have hBridge52 : q11EdgeS004G022082P08AtanSeries.hi = N3.frac (292457387579623903581321446536770673863938747590701579182638920257280335473892904927374476937592148104662136571493276738576799725831335880052977494355120297) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_398d9e65d5be2eea
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (292457387575066138632034013426762012478316936140058732573489318784399387618247968096148087478933327155429806258678778033153937125787903376155432075342606167 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (292457387575066138632034013426762012478316936140058732573489318784399387618247968096148087478933327155429806258678778033153937125787903376155432075342606167 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanH0) - ((q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanP6) / (13 : Rat))) = q11EdgeS004G022082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (292457387579623903581321446536770673863938747590701579182638920257280335473892904927374476937592148104662136571493276738576799725831335880052977494355120297 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (292457387579623903581321446536770673863938747590701579182638920257280335473892904927374476937592148104662136571493276738576799725831335880052977494355120297 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanH0) + ((q11EdgeS004G022082P08AtanDown * q11EdgeS004G022082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P08AtanUp - q11EdgeS004G022082P08AtanDown)) = q11EdgeS004G022082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_409e50e7db8f6304 : q11EdgeS004G022082P08AtanShifted.lo = N3.frac (156585790055323854708433630958511249948019870584339541937345470795422284605766333198374492795370732703867754178042266297738725303838290706603669411570408273612034856520103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_552d44afa32939bc : q11EdgeS004G022082P08AtanShifted.hi = N3.frac (156585790055758517045868828604561821934526052425047175883766681182962908926977147923609811610028660374925717402907432575114900864347296499964273732310733261806088924886617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanShifted_exact : atanS q11EdgeS004G022082P08AtanReduced = q11EdgeS004G022082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082P08AtanReduced q11EdgeS004G022082P08AtanRatio q11EdgeS004G022082P08AtanIndex q11EdgeS004G022082P08AtanSeries q11EdgeS004G022082P08AtanShifted
    q11EdgeS004G022082P08AtanIndex_exact q11EdgeS004G022082P08AtanRatio_exact q11EdgeS004G022082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082P08AtanSeries.lo = N3.frac (292457387575066138632034013426762012478316936140058732573489318784399387618247968096148087478933327155429806258678778033153937125787903376155432075342606167) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6560c602f2c7e13
  have hBridge9 : q11EdgeS004G022082P08AtanSeries.hi = N3.frac (292457387579623903581321446536770673863938747590701579182638920257280335473892904927374476937592148104662136571493276738576799725831335880052977494355120297) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_398d9e65d5be2eea
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (292457387575066138632034013426762012478316936140058732573489318784399387618247968096148087478933327155429806258678778033153937125787903376155432075342606167 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (156585790055323854708433630958511249948019870584339541937345470795422284605766333198374492795370732703867754178042266297738725303838290706603669411570408273612034856520103 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G022082P08AtanSeries.lo) = N3.frac (156585790055323854708433630958511249948019870584339541937345470795422284605766333198374492795370732703867754178042266297738725303838290706603669411570408273612034856520103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (292457387579623903581321446536770673863938747590701579182638920257280335473892904927374476937592148104662136571493276738576799725831335880052977494355120297 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (156585790055758517045868828604561821934526052425047175883766681182962908926977147923609811610028660374925717402907432575114900864347296499964273732310733261806088924886617 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G022082P08AtanSeries.hi) = N3.frac (156585790055758517045868828604561821934526052425047175883766681182962908926977147923609811610028660374925717402907432575114900864347296499964273732310733261806088924886617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082P08AtanShifted.lo = N3.frac (156585790055323854708433630958511249948019870584339541937345470795422284605766333198374492795370732703867754178042266297738725303838290706603669411570408273612034856520103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_409e50e7db8f6304
  have hBridge21 : q11EdgeS004G022082P08AtanShifted.hi = N3.frac (156585790055758517045868828604561821934526052425047175883766681182962908926977147923609811610028660374925717402907432575114900864347296499964273732310733261806088924886617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_552d44afa32939bc
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (156585790055323854708433630958511249948019870584339541937345470795422284605766333198374492795370732703867754178042266297738725303838290706603669411570408273612034856520103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (156585790055323854708433630958511249948019870584339541937345470795422284605766333198374492795370732703867754178042266297738725303838290706603669411570408273612034856520103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G022082P08AtanSeries.lo) = q11EdgeS004G022082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (156585790055758517045868828604561821934526052425047175883766681182962908926977147923609811610028660374925717402907432575114900864347296499964273732310733261806088924886617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (156585790055758517045868828604561821934526052425047175883766681182962908926977147923609811610028660374925717402907432575114900864347296499964273732310733261806088924886617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G022082P08AtanSeries.hi) = q11EdgeS004G022082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0a4013829d84de24 : q11EdgeS004G022082P08AtanPositive.lo = N3.frac (157560436323100219526030159946129888907073242468777782854945644211359697873488098015634518192758440204049391456655462043079397305408184394771834286062407799167827629640103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_224dbaf827ee0cb7 : q11EdgeS004G022082P08AtanPositive.hi = N3.frac (157560436323534881864465316087817679525135577534132763832424245555958765753742117898177036082795115198544291132453926068657488628493999157578308502372322410911192567182937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P08AtanPositive_exact : atanP q11EdgeS004G022082P08AtanMagnitude = q11EdgeS004G022082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082P08AtanMagnitude q11EdgeS004G022082P08AtanReduced q11EdgeS004G022082P08AtanShifted q11EdgeS004G022082P08AtanPositive
    q11EdgeS004G022082P08AtanReduced_exact q11EdgeS004G022082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P08AtanMagnitude = N3.frac (4642314197229323674519) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (1 : Int) * 4619745136950000000000 < (4642314197229323674519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22569060279323674518 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082P08AtanShifted.lo = N3.frac (156585790055323854708433630958511249948019870584339541937345470795422284605766333198374492795370732703867754178042266297738725303838290706603669411570408273612034856520103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_409e50e7db8f6304
  have hBridge24 : q11EdgeS004G022082P08AtanShifted.hi = N3.frac (156585790055758517045868828604561821934526052425047175883766681182962908926977147923609811610028660374925717402907432575114900864347296499964273732310733261806088924886617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_552d44afa32939bc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (156585790055758517045868828604561821934526052425047175883766681182962908926977147923609811610028660374925717402907432575114900864347296499964273732310733261806088924886617 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (157560436323100219526030159946129888907073242468777782854945644211359697873488098015634518192758440204049391456655462043079397305408184394771834286062407799167827629640103 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P08AtanShifted.hi) = N3.frac (157560436323100219526030159946129888907073242468777782854945644211359697873488098015634518192758440204049391456655462043079397305408184394771834286062407799167827629640103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (156585790055323854708433630958511249948019870584339541937345470795422284605766333198374492795370732703867754178042266297738725303838290706603669411570408273612034856520103 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (157560436323534881864465316087817679525135577534132763832424245555958765753742117898177036082795115198544291132453926068657488628493999157578308502372322410911192567182937 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P08AtanShifted.lo) = N3.frac (157560436323534881864465316087817679525135577534132763832424245555958765753742117898177036082795115198544291132453926068657488628493999157578308502372322410911192567182937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082P08AtanPositive.lo = N3.frac (157560436323100219526030159946129888907073242468777782854945644211359697873488098015634518192758440204049391456655462043079397305408184394771834286062407799167827629640103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a4013829d84de24
  have hBridge46 : q11EdgeS004G022082P08AtanPositive.hi = N3.frac (157560436323534881864465316087817679525135577534132763832424245555958765753742117898177036082795115198544291132453926068657488628493999157578308502372322410911192567182937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_224dbaf827ee0cb7
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (157560436323100219526030159946129888907073242468777782854945644211359697873488098015634518192758440204049391456655462043079397305408184394771834286062407799167827629640103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (157560436323100219526030159946129888907073242468777782854945644211359697873488098015634518192758440204049391456655462043079397305408184394771834286062407799167827629640103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P08AtanShifted.hi) = q11EdgeS004G022082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (157560436323534881864465316087817679525135577534132763832424245555958765753742117898177036082795115198544291132453926068657488628493999157578308502372322410911192567182937 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (157560436323534881864465316087817679525135577534132763832424245555958765753742117898177036082795115198544291132453926068657488628493999157578308502372322410911192567182937 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P08AtanShifted.lo) = q11EdgeS004G022082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082P08AtanValue_exact : atanI q11EdgeS004G022082P08AtanArgument = q11EdgeS004G022082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082P08AtanArgument q11EdgeS004G022082P08AtanMagnitude q11EdgeS004G022082P08AtanPositive q11EdgeS004G022082P08AtanValue
    q11EdgeS004G022082P08AtanMagnitude_exact q11EdgeS004G022082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P08AtanArgument = N3.frac (4642314197229323674519) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (0 : Int) * 4619745136950000000000 ≤ (4642314197229323674519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4642314197229323674519 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P08AtanPositive.lo = N3.frac (157560436323100219526030159946129888907073242468777782854945644211359697873488098015634518192758440204049391456655462043079397305408184394771834286062407799167827629640103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a4013829d84de24
  have hBridge10 : q11EdgeS004G022082P08AtanPositive.hi = N3.frac (157560436323534881864465316087817679525135577534132763832424245555958765753742117898177036082795115198544291132453926068657488628493999157578308502372322410911192567182937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_224dbaf827ee0cb7
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (866233611547 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (157560436323100219526030159946129888907073242468777782854945644211359697873488098015634518192758440204049391456655462043079397305408184394771834286062407799167827629640103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 122130977263610662282623790727797834925321743934362713898790717476188190225108877717504879591484706974310701827799774412510177645197930060741882591527855275377314578300928 rfl
  have hInt13 : (157560436323100219526030159946129888907073242468777782854945644211359697873488098015634518192758440204049391456655462043079397305408184394771834286062407799167827629640103 : Int) * 1099511627776 < ((866233611547 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77860721863833064028606854201671571286156447477325997909850313985251624850640586969882410595174842666072450687562019476663801468719994649120291243736144724622685421699071 rfl
  have hBridge14 : (rdn q11EdgeS004G022082P08AtanPositive.lo) = N3.frac (866233611547) 1099511627776 := root129_rdn_cert (866233611547 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((866233611551 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (157560436323534881864465316087817679525135577534132763832424245555958765753742117898177036082795115198544291132453926068657488628493999157578308502372322410911192567182937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 72175147040621320798210390168751034865647516309139080771054202283994419652654459168504567269039520145097565659282794253957492001963577443503931250082920703299642458111 rfl
  have hInt17 : (157560436323534881864465316087817679525135577534132763832424245555958765753742117898177036082795115198544291132453926068657488628493999157578308502372322410911192567182937 : Int) * 1099511627776 ≤ (866233611551 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 199919523980403104990432434539300655176612543895379572727869977259155820656096810228218785619390510120238054949702511094920021621915961132418669904013917079296700357541888 rfl
  have hBridge18 : (rup q11EdgeS004G022082P08AtanPositive.hi) = N3.frac (866233611551) 1099511627776 := root129_rup_cert (866233611551 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082P08AtanValue.lo = N3.frac (866233611547) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G022082P08AtanValue.hi = N3.frac (866233611551) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866233611547 : Int) * 1099511627776 = (866233611547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082P08AtanPositive.lo) = q11EdgeS004G022082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (866233611551 : Int) * 1099511627776 = (866233611551 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082P08AtanPositive.hi) = q11EdgeS004G022082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082P08 : EV := ⟨⟨((-21267766039 : Rat) / 274877906944), ((-85071064149 : Rat) / 1099511627776)⟩, ⟨((261895860763 : Rat) / 2199023255552), ((261895860769 : Rat) / 2199023255552)⟩, ⟨((866233611547 : Rat) / 1099511627776), ((866233611551 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G022082P08AtU_exact : edge q11EdgeS004G022082P08U q11EdgeS004G022082Y = q11EdgeS004G022082P08 := by
  refine q11Edge082_exact q11EdgeS004G022082P08U q11EdgeS004G022082Y q11EdgeS004G022082P08LogArgument q11EdgeS004G022082P08AtanArgument q11EdgeS004G022082P08LogValue q11EdgeS004G022082P08AtanValue q11EdgeS004G022082P08
    q11EdgeS004G022082P08LogArgument_exact q11EdgeS004G022082P08AtanArgument_exact q11EdgeS004G022082P08LogValue_exact q11EdgeS004G022082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P08U = N3.frac (4642314197229323674519) (5813945009834792405000) := rfl
  have hBridge5 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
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
  have hInt17 : 0 < (5813945009834792405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5813945009834792404999 rfl
  have hInt18 : (0 : Int) * 5813945009834792405000 ≤ (4642314197229323674519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4642314197229323674519 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082P08LogValue.lo = N3.frac (261895860763) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G022082P08LogValue.hi = N3.frac (261895860769) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (261895860763 : Int) * (2199023255552 : Int) = (261895860763 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.lo) = N3.frac (261895860763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (261895860769 : Int) * (2199023255552 : Int) = (261895860769 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.hi) = N3.frac (261895860769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082P08AtanValue.lo = N3.frac (866233611547) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G022082P08AtanValue.hi = N3.frac (866233611551) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((261895860763 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1937127394789 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1937127394789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4642314197229323674519 : Int) * (-1937127394789 : Int) * (12785000283127209852121183682560000 : Int) = (-8992754006670827691617431052681491 : Int) * 5813945009834792405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.lo) - (1 : Rat))) = N3.frac (-8992754006670827691617431052681491) (12785000283127209852121183682560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (866233611547 : Int) * (9988281471193132696969674752 : Int) = (6252778928760763463065078125 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082P08AtanValue.lo) = N3.frac (6252778928760763463065078125) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8992754006670827691617431052681491 : Int) * 9988281471193132696969674752 + (6252778928760763463065078125 : Int) * 12785000283127209852121183682560000) * (12785000283127209852121183682560000 : Int) = (-989196977857050458894131052681491 : Int) * 12785000283127209852121183682560000 * 9988281471193132696969674752 := rfl
  have hBridge57 : ((q11EdgeS004G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P08AtanValue.lo)) = N3.frac (-989196977857050458894131052681491) (12785000283127209852121183682560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((261895860769 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1937127394783 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1937127394783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4642314197229323674519 : Int) * (-1937127394783 : Int) * (12785000283127209852121183682560000 : Int) = (-8992754006642973806434055110634377 : Int) * 5813945009834792405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.hi) - (1 : Rat))) = N3.frac (-8992754006642973806434055110634377) (12785000283127209852121183682560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (866233611551 : Int) * (9988281471193132696969674752 : Int) = (6252778928789636870171015625 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082P08AtanValue.hi) = N3.frac (6252778928789636870171015625) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12785000283127209852121183682560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8992754006642973806434055110634377 : Int) * 9988281471193132696969674752 + (6252778928789636870171015625 : Int) * 12785000283127209852121183682560000) * (12785000283127209852121183682560000 : Int) = (-989196977792238612615155110634377 : Int) * 12785000283127209852121183682560000 * 9988281471193132696969674752 := rfl
  have hBridge77 : ((q11EdgeS004G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P08AtanValue.hi)) = N3.frac (-989196977792238612615155110634377) (12785000283127209852121183682560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12785000283127209852121183682560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-85071064156 : Int) * 12785000283127209852121183682560000 ≤ (-989196977857050458894131052681491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5687655342222679158827519242665984 rfl
  have hInt80 : (-989196977857050458894131052681491 : Int) * 1099511627776 < ((-85071064156 : Int)+1) * 12785000283127209852121183682560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7097344940904530693293664439894015 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P08AtanValue.lo))) = N3.frac (-85071064156) 1099511627776 := root129_rdn_cert (-85071064156 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12785000283127209852121183682560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-85071064149 : Int)-1) * 12785000283127209852121183682560000 < (-989196977792238612615155110634377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239032244824146692665772970344447 rfl
  have hInt84 : (-989196977792238612615155110634377 : Int) * 1099511627776 ≤ (-85071064149 : Int) * 12785000283127209852121183682560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12545968038303063159455410712215552 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P08AtanValue.hi))) = N3.frac (-85071064149) 1099511627776 := root129_rup_cert (-85071064149 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082P08.g.lo = N3.frac (-21267766039) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-85071064156 : Int) * 274877906944 = (-21267766039 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P08AtanValue.lo))) = q11EdgeS004G022082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082P08.g.hi = N3.frac (-85071064149) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-85071064149 : Int) * 1099511627776 = (-85071064149 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P08AtanValue.hi))) = q11EdgeS004G022082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082P08.l.lo = N3.frac (261895860763) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (261895860763 : Int) * 2199023255552 = (261895860763 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.lo) = q11EdgeS004G022082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082P08.l.hi = N3.frac (261895860769) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (261895860769 : Int) * 2199023255552 = (261895860769 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P08LogValue.hi) = q11EdgeS004G022082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082P08.a.lo = N3.frac (866233611547) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (866233611547 : Int) * 1099511627776 = (866233611547 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G022082P08AtanValue.lo = q11EdgeS004G022082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082P08.a.hi = N3.frac (866233611551) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (866233611551 : Int) * 1099511627776 = (866233611551 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G022082P08AtanValue.hi = q11EdgeS004G022082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082P08_exact : edge (q11EdgeS004G022082X - pinnedEdge 8) q11EdgeS004G022082Y = q11EdgeS004G022082P08 := by
  rw [q11EdgeS004G022082P08U_exact]
  exact q11EdgeS004G022082P08AtU_exact

end Li2Lean.P0.Q11Data
end
