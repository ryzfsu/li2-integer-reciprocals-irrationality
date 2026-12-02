/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G012.Coordinates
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
def q11EdgeS002G012082P07U : Rat := ((199212465739521724547 : Rat) / 157039118773900780625)
def q11EdgeS002G012082P07LogArgument : Rat := ((40332203031365911207316778411968942355209 : Rat) / 24661284825283316616645395751984375390625)
def q11EdgeS002G012082P07AtanArgument : Rat := ((199212465739521724547 : Rat) / 25428262334375000000)
theorem q11EdgeS002G012082P07U_exact : q11EdgeS002G012082X - pinnedEdge 7 = q11EdgeS002G012082P07U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157039118773900780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 32 - (36 : Int) * 1256312950191206245000) * (157039118773900780625 : Int) = (199212465739521724547 : Int) * 1256312950191206245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G012082X - pinnedEdge 7) = N3.frac (199212465739521724547) (157039118773900780625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082P07U = N3.frac (199212465739521724547) (157039118773900780625) := rfl
  have hInt9 : (157039118773900780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157039118773900780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199212465739521724547 : Int) * 157039118773900780625 = (199212465739521724547 : Int) * 157039118773900780625 := rfl
  have hBridge12 : (q11EdgeS002G012082X - pinnedEdge 7) = q11EdgeS002G012082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082P07LogArgument_exact : q11EdgeS002G012082P07U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082P07LogArgument := by
  have hBridge1 : q11EdgeS002G012082P07U = N3.frac (199212465739521724547) (157039118773900780625) := rfl
  have hInt2 : (157039118773900780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157039118773900780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24661284825283316616645395751984375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199212465739521724547 : Int) * (199212465739521724547 : Int) * (24661284825283316616645395751984375390625 : Int) = (39685606506020116883010137786968942355209 : Int) * 157039118773900780625 * 157039118773900780625 := rfl
  have hBridge6 : (q11EdgeS002G012082P07U * q11EdgeS002G012082P07U) = N3.frac (39685606506020116883010137786968942355209) (24661284825283316616645395751984375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07U ^ 2) = (q11EdgeS002G012082P07U * q11EdgeS002G012082P07U) := pow_two q11EdgeS002G012082P07U
  have hBridge8 : (q11EdgeS002G012082P07U ^ 2) = N3.frac (39685606506020116883010137786968942355209) (24661284825283316616645395751984375390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt10 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40685219735000000 : Int) * (40685219735000000 : Int) * (63132889152725290538612213125080001 : Int) = (1655287104885233470225000000000000 : Int) * 251262590038241249 * 251262590038241249 := rfl
  have hBridge14 : (q11EdgeS002G012082Y * q11EdgeS002G012082Y) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G012082Y ^ 2) = (q11EdgeS002G012082Y * q11EdgeS002G012082Y) := pow_two q11EdgeS002G012082Y
  have hBridge16 : (q11EdgeS002G012082Y ^ 2) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := hBridge15.trans hBridge14
  have hInt17 : (24661284825283316616645395751984375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24661284825283316616645395751984375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39685606506020116883010137786968942355209 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 24661284825283316616645395751984375390625) * (24661284825283316616645395751984375390625 : Int) = (40332203031365911207316778411968942355209 : Int) * 24661284825283316616645395751984375390625 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082P07U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (40332203031365911207316778411968942355209) (24661284825283316616645395751984375390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082P07LogArgument = N3.frac (40332203031365911207316778411968942355209) (24661284825283316616645395751984375390625) := rfl
  have hInt23 : (24661284825283316616645395751984375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24661284825283316616645395751984375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40332203031365911207316778411968942355209 : Int) * 24661284825283316616645395751984375390625 = (40332203031365911207316778411968942355209 : Int) * 24661284825283316616645395751984375390625 := rfl
  have hBridge26 : ((q11EdgeS002G012082P07U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082P07AtanArgument_exact : q11EdgeS002G012082P07U / q11EdgeS002G012082Y = q11EdgeS002G012082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G012082P07U = N3.frac (199212465739521724547) (157039118773900780625) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (157039118773900780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25428262334375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199212465739521724547 : Int) * 251262590038241249 * (25428262334375000000 : Int) = (199212465739521724547 : Int) * 157039118773900780625 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082P07U / q11EdgeS002G012082Y) = N3.frac (199212465739521724547) (25428262334375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082P07AtanArgument = N3.frac (199212465739521724547) (25428262334375000000) := rfl
  have hInt10 : (25428262334375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25428262334375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199212465739521724547 : Int) * 25428262334375000000 = (199212465739521724547 : Int) * 25428262334375000000 := rfl
  have hBridge13 : (q11EdgeS002G012082P07U / q11EdgeS002G012082Y) = q11EdgeS002G012082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082P07LogK : Int := 1
def q11EdgeS002G012082P07LogDown : Rat := ((449548011397 : Rat) / 549755813888)
def q11EdgeS002G012082P07LogUp : Rat := ((899096022795 : Rat) / 1099511627776)
def q11EdgeS002G012082P07LogY : Rat := ((-100207802491 : Rat) / 999303825285)
theorem q11EdgeS002G012082P07LogK_exact : logRed q11EdgeS002G012082P07LogArgument = q11EdgeS002G012082P07LogK := by
  have hBridge1 : q11EdgeS002G012082P07LogArgument = N3.frac (40332203031365911207316778411968942355209) (24661284825283316616645395751984375390625) := rfl
  have hInt2 : (24661284825283316616645395751984375390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2179775389857326234227189631488156360939 : Int) * 40332203031365911207316778411968942355209 + (-3564905243556809175856466087607640372738 : Int) * 24661284825283316616645395751984375390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082P07LogArgument.num = (40332203031365911207316778411968942355209 : Int) ∧ q11EdgeS002G012082P07LogArgument.den = (24661284825283316616645395751984375390625 : Nat) := N3.canonical hInt2 (2179775389857326234227189631488156360939) (-3564905243556809175856466087607640372738) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40332203031365911207316778411968942355209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40332203031365911207316778411968942355209 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40332203031365911207316778411968942355209 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24661284825283316616645395751984375390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24661284825283316616645395751984375390625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24661284825283316616645395751984375390625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24661284825283316616645395751984375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24661284825283316616645395751984375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40332203031365911207316778411968942355209 : Int) * 1 * (24661284825283316616645395751984375390625 : Int) = (40332203031365911207316778411968942355209 : Int) * 24661284825283316616645395751984375390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082P07LogArgument / pow2z (0 : Int)) = N3.frac (40332203031365911207316778411968942355209) (24661284825283316616645395751984375390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24661284825283316616645395751984375390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24661284825283316616645395751984375390624 rfl
  have hInt41 : (4 : Int) * 24661284825283316616645395751984375390625 < (40332203031365911207316778411968942355209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22351469792964467155368752227969325503126 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G012082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G012082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40332203031365911207316778411968942355209 : Int) - (Nat.log2 24661284825283316616645395751984375390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G012082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G012082P07LogDown_exact : rdn (q11EdgeS002G012082P07LogArgument / pow2z q11EdgeS002G012082P07LogK) = q11EdgeS002G012082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G012082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P07LogArgument = N3.frac (40332203031365911207316778411968942355209) (24661284825283316616645395751984375390625) := rfl
  have hInt10 : (24661284825283316616645395751984375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49322569650566633233290791503968750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40332203031365911207316778411968942355209 : Int) * 1 * (49322569650566633233290791503968750781250 : Int) = (40332203031365911207316778411968942355209 : Int) * 24661284825283316616645395751984375390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P07LogArgument / pow2z q11EdgeS002G012082P07LogK) = N3.frac (40332203031365911207316778411968942355209) (49322569650566633233290791503968750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49322569650566633233290791503968750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899096022794 : Int) * 49322569650566633233290791503968750781250 ≤ (40332203031365911207316778411968942355209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4744327699697035337678636250503474872684 rfl
  have hInt18 : (40332203031365911207316778411968942355209 : Int) * 1099511627776 < ((899096022794 : Int)+1) * 49322569650566633233290791503968750781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44578241950869597895612155253465275908565 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082P07LogArgument / pow2z q11EdgeS002G012082P07LogK)) = N3.frac (899096022794) 1099511627776 := root129_rdn_cert (899096022794 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P07LogDown = N3.frac (449548011397) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899096022794 : Int) * 549755813888 = (449548011397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082P07LogArgument / pow2z q11EdgeS002G012082P07LogK)) = q11EdgeS002G012082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P07LogUp_exact : rup (q11EdgeS002G012082P07LogArgument / pow2z q11EdgeS002G012082P07LogK) = q11EdgeS002G012082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G012082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P07LogArgument = N3.frac (40332203031365911207316778411968942355209) (24661284825283316616645395751984375390625) := rfl
  have hInt10 : (24661284825283316616645395751984375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49322569650566633233290791503968750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40332203031365911207316778411968942355209 : Int) * 1 * (49322569650566633233290791503968750781250 : Int) = (40332203031365911207316778411968942355209 : Int) * 24661284825283316616645395751984375390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P07LogArgument / pow2z q11EdgeS002G012082P07LogK) = N3.frac (40332203031365911207316778411968942355209) (49322569650566633233290791503968750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49322569650566633233290791503968750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899096022795 : Int)-1) * 49322569650566633233290791503968750781250 < (40332203031365911207316778411968942355209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4744327699697035337678636250503474872683 rfl
  have hInt18 : (40332203031365911207316778411968942355209 : Int) * 1099511627776 ≤ (899096022795 : Int) * 49322569650566633233290791503968750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44578241950869597895612155253465275908566 rfl
  have hBridge19 : (rup (q11EdgeS002G012082P07LogArgument / pow2z q11EdgeS002G012082P07LogK)) = N3.frac (899096022795) 1099511627776 := root129_rup_cert (899096022795 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P07LogUp = N3.frac (899096022795) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899096022795 : Int) * 1099511627776 = (899096022795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082P07LogArgument / pow2z q11EdgeS002G012082P07LogK)) = q11EdgeS002G012082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P07LogY_exact : logCoordinate q11EdgeS002G012082P07LogDown = q11EdgeS002G012082P07LogY := by
  have hBridge1 : q11EdgeS002G012082P07LogDown = N3.frac (449548011397) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((449548011397 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-100207802491 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082P07LogDown - (1 : Rat)) = N3.frac (-100207802491) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((449548011397 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (999303825285 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082P07LogDown + (1 : Rat)) = N3.frac (999303825285) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100207802491 : Int) * 549755813888 * (999303825285 : Int) = (-100207802491 : Int) * 549755813888 * (999303825285 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082P07LogDown - (1 : Rat)) / (q11EdgeS002G012082P07LogDown + (1 : Rat))) = N3.frac (-100207802491) (999303825285) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082P07LogDown = ((q11EdgeS002G012082P07LogDown - (1 : Rat)) / (q11EdgeS002G012082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082P07LogDown = N3.frac (-100207802491) (999303825285) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt23 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100207802491 : Int) * 999303825285 = (-100207802491 : Int) * 999303825285 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082P07LogDown = q11EdgeS002G012082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082P07LogH0 : Rat := ((76723481821143937015704763748075426240842057620079257042614977981775527483267591241951759428230726404530127561866549516732 : Rat) / 76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125)
def q11EdgeS002G012082P07LogH1 : Rat := ((25679177302198749649238714072968081612482118295005353464211310852633342551931232457446807911860847 : Rat) / 76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125)
def q11EdgeS002G012082P07LogH2 : Rat := ((15446804255222875142174601010909188053214192171245661343935390019592300512 : Rat) / 76678926543748716739786052897808310097399189839746225921346135108565203125)
def q11EdgeS002G012082P07LogH3 : Rat := ((11055898042801432604468764428066984768847042086727 : Rat) / 76785801996442593723444425383378564860860920048125)
def q11EdgeS002G012082P07LogH4 : Rat := ((1230562657849138805654356 : Rat) / 10984689487521571858643475)
def q11EdgeS002G012082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P07LogP1 : Rat := ((10041603680075265805081 : Rat) / 998608135229233805331225)
def q11EdgeS002G012082P07LogP2 : Rat := ((100833804467701121170564729537574491085416561 : Rat) / 997218207746007710694083446537383959231960000625)
def q11EdgeS002G012082P07LogP3 : Rat := ((1012533102018857356959110355348901595445514698182097215001915346441 : Rat) / 995830214853879438179039648023484546719469997918782154822677079332015625)
def q11EdgeS002G012082P07LogP4 : Rat := ((10167456123430582584130287759212865183676410705989688730910078623898547612386890893066721 : Rat) / 994444153860159792889584744543808086073986802229911973292175778275741155484815390639950000390625)
def q11EdgeS002G012082P07LogP5 : Rat := ((102097564826044334072102353268182284454142277447359576393535896770045531888644149968490181750250453837113809401 : Rat) / 993060022075907439158209114767766501893846256361456576368270949057537814758121924492520142327746404098386893957509765625)
def q11EdgeS002G012082P07LogP6 : Rat := ((1025223282683929800275014190434974557206486295599889697733965577333143928535237231016688553496083112483908763141336192181989051366481 : Rat) / 991677816815923684033175740956374978470762398661465580631135498219523130318584713430058766878447416054612342112400221056568030224953125244140625)
theorem q11EdgeS002G012082P07LogH6_exact : hsum (q11EdgeS002G012082P07LogY ^ 2) 6 0 = q11EdgeS002G012082P07LogH6 := by
  have hBridge1 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt2 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge6 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge8 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082P07LogH5_exact : hsum (q11EdgeS002G012082P07LogY ^ 2) 5 1 = q11EdgeS002G012082P07LogH5 := by
  have hBridge1 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt2 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge6 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge8 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10041603680075265805081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 998608135229233805331225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH6)) = q11EdgeS002G012082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P07LogY ^ 2) 5 0 q11EdgeS002G012082P07LogH6 q11EdgeS002G012082P07LogH5 q11EdgeS002G012082P07LogH6_exact hBridge32
theorem q11EdgeS002G012082P07LogH4_exact : hsum (q11EdgeS002G012082P07LogY ^ 2) 4 2 = q11EdgeS002G012082P07LogH4 := by
  have hBridge1 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt2 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge6 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge8 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P07LogH4 = N3.frac (1230562657849138805654356) (10984689487521571858643475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10984689487521571858643475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10041603680075265805081 : Int) * (1 : Int) * (10984689487521571858643475 : Int) = (10041603680075265805081 : Int) * 998608135229233805331225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH5) = N3.frac (10041603680075265805081) (10984689487521571858643475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10984689487521571858643475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10984689487521571858643475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10984689487521571858643475 + (10041603680075265805081 : Int) * 9) * (10984689487521571858643475 : Int) = (1230562657849138805654356 : Int) * 9 * 10984689487521571858643475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH5)) = N3.frac (1230562657849138805654356) (10984689487521571858643475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10984689487521571858643475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10984689487521571858643475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1230562657849138805654356 : Int) * 10984689487521571858643475 = (1230562657849138805654356 : Int) * 10984689487521571858643475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH5)) = q11EdgeS002G012082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P07LogY ^ 2) 4 1 q11EdgeS002G012082P07LogH5 q11EdgeS002G012082P07LogH4 q11EdgeS002G012082P07LogH5_exact hBridge32
theorem q11EdgeS002G012082P07LogH3_exact : hsum (q11EdgeS002G012082P07LogY ^ 2) 3 3 = q11EdgeS002G012082P07LogH3 := by
  have hBridge1 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt2 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge6 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge8 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P07LogH3 = N3.frac (11055898042801432604468764428066984768847042086727) (76785801996442593723444425383378564860860920048125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P07LogH4 = N3.frac (1230562657849138805654356) (10984689487521571858643475) := rfl
  have hInt19 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10984689487521571858643475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10969400285206084817634917911911223551551560006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10041603680075265805081 : Int) * (1230562657849138805654356 : Int) * (10969400285206084817634917911911223551551560006875 : Int) = (12356822513621112404835216593680173899354582836 : Int) * 998608135229233805331225 * 10984689487521571858643475 := rfl
  have hBridge23 : ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH4) = N3.frac (12356822513621112404835216593680173899354582836) (10969400285206084817634917911911223551551560006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10969400285206084817634917911911223551551560006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76785801996442593723444425383378564860860920048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10969400285206084817634917911911223551551560006875 + (12356822513621112404835216593680173899354582836 : Int) * 7) * (76785801996442593723444425383378564860860920048125 : Int) = (11055898042801432604468764428066984768847042086727 : Int) * 7 * 10969400285206084817634917911911223551551560006875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH4)) = N3.frac (11055898042801432604468764428066984768847042086727) (76785801996442593723444425383378564860860920048125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76785801996442593723444425383378564860860920048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76785801996442593723444425383378564860860920048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11055898042801432604468764428066984768847042086727 : Int) * 76785801996442593723444425383378564860860920048125 = (11055898042801432604468764428066984768847042086727 : Int) * 76785801996442593723444425383378564860860920048125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH4)) = q11EdgeS002G012082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P07LogY ^ 2) 3 2 q11EdgeS002G012082P07LogH4 q11EdgeS002G012082P07LogH3 q11EdgeS002G012082P07LogH4_exact hBridge32
theorem q11EdgeS002G012082P07LogH2_exact : hsum (q11EdgeS002G012082P07LogY ^ 2) 2 4 = q11EdgeS002G012082P07LogH2 := by
  have hBridge1 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt2 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge6 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge8 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P07LogH2 = N3.frac (15446804255222875142174601010909188053214192171245661343935390019592300512) (76678926543748716739786052897808310097399189839746225921346135108565203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P07LogH3 = N3.frac (11055898042801432604468764428066984768847042086727) (76785801996442593723444425383378564860860920048125) := rfl
  have hInt19 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76785801996442593723444425383378564860860920048125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76678926543748716739786052897808310097399189839746225921346135108565203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10041603680075265805081 : Int) * (11055898042801432604468764428066984768847042086727 : Int) * (76678926543748716739786052897808310097399189839746225921346135108565203125 : Int) = (111018946473131794217390431347526033734354203296416159666162997879259887 : Int) * 998608135229233805331225 * 76785801996442593723444425383378564860860920048125 := rfl
  have hBridge23 : ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH3) = N3.frac (111018946473131794217390431347526033734354203296416159666162997879259887) (76678926543748716739786052897808310097399189839746225921346135108565203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76678926543748716739786052897808310097399189839746225921346135108565203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76678926543748716739786052897808310097399189839746225921346135108565203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76678926543748716739786052897808310097399189839746225921346135108565203125 + (111018946473131794217390431347526033734354203296416159666162997879259887 : Int) * 5) * (76678926543748716739786052897808310097399189839746225921346135108565203125 : Int) = (15446804255222875142174601010909188053214192171245661343935390019592300512 : Int) * 5 * 76678926543748716739786052897808310097399189839746225921346135108565203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH3)) = N3.frac (15446804255222875142174601010909188053214192171245661343935390019592300512) (76678926543748716739786052897808310097399189839746225921346135108565203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76678926543748716739786052897808310097399189839746225921346135108565203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76678926543748716739786052897808310097399189839746225921346135108565203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15446804255222875142174601010909188053214192171245661343935390019592300512 : Int) * 76678926543748716739786052897808310097399189839746225921346135108565203125 = (15446804255222875142174601010909188053214192171245661343935390019592300512 : Int) * 76678926543748716739786052897808310097399189839746225921346135108565203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH3)) = q11EdgeS002G012082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P07LogY ^ 2) 2 3 q11EdgeS002G012082P07LogH3 q11EdgeS002G012082P07LogH2 q11EdgeS002G012082P07LogH3_exact hBridge32
theorem q11EdgeS002G012082P07LogH1_exact : hsum (q11EdgeS002G012082P07LogY ^ 2) 1 5 = q11EdgeS002G012082P07LogH1 := by
  have hBridge1 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt2 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge6 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge8 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P07LogH1 = N3.frac (25679177302198749649238714072968081612482118295005353464211310852633342551931232457446807911860847) (76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P07LogH2 = N3.frac (15446804255222875142174601010909188053214192171245661343935390019592300512) (76678926543748716739786052897808310097399189839746225921346135108565203125) := rfl
  have hInt19 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76678926543748716739786052897808310097399189839746225921346135108565203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10041603680075265805081 : Int) * (15446804255222875142174601010909188053214192171245661343935390019592300512 : Int) * (76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 : Int) = (155110686454648298406038963010340736583123704437612816378799210222652894487637431021424568501472 : Int) * 998608135229233805331225 * 76678926543748716739786052897808310097399189839746225921346135108565203125 := rfl
  have hBridge23 : ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH2) = N3.frac (155110686454648298406038963010340736583123704437612816378799210222652894487637431021424568501472) (76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 + (155110686454648298406038963010340736583123704437612816378799210222652894487637431021424568501472 : Int) * 3) * (76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 : Int) = (25679177302198749649238714072968081612482118295005353464211310852633342551931232457446807911860847 : Int) * 3 * 76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH2)) = N3.frac (25679177302198749649238714072968081612482118295005353464211310852633342551931232457446807911860847) (76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25679177302198749649238714072968081612482118295005353464211310852633342551931232457446807911860847 : Int) * 76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 = (25679177302198749649238714072968081612482118295005353464211310852633342551931232457446807911860847 : Int) * 76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH2)) = q11EdgeS002G012082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P07LogY ^ 2) 1 4 q11EdgeS002G012082P07LogH2 q11EdgeS002G012082P07LogH1 q11EdgeS002G012082P07LogH2_exact hBridge32
theorem q11EdgeS002G012082P07LogH0_exact : hsum (q11EdgeS002G012082P07LogY ^ 2) 0 6 = q11EdgeS002G012082P07LogH0 := by
  have hBridge1 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt2 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge6 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge8 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P07LogH0 = N3.frac (76723481821143937015704763748075426240842057620079257042614977981775527483267591241951759428230726404530127561866549516732) (76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P07LogH1 = N3.frac (25679177302198749649238714072968081612482118295005353464211310852633342551931232457446807911860847) (76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125) := rfl
  have hInt19 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10041603680075265805081 : Int) * (25679177302198749649238714072968081612482118295005353464211310852633342551931232457446807911860847 : Int) * (76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 : Int) = (257860121299064200522661910957405595015895880247100662258114904345115746892203056027708468994253288954336727138297563607 : Int) * 998608135229233805331225 * 76572199847232304052498025329873222627696983771703221943497534927232068972330785079276150030078125 := rfl
  have hBridge23 : ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH1) = N3.frac (257860121299064200522661910957405595015895880247100662258114904345115746892203056027708468994253288954336727138297563607) (76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 + (257860121299064200522661910957405595015895880247100662258114904345115746892203056027708468994253288954336727138297563607 : Int) * 1) * (76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 : Int) = (76723481821143937015704763748075426240842057620079257042614977981775527483267591241951759428230726404530127561866549516732 : Int) * 1 * 76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH1)) = N3.frac (76723481821143937015704763748075426240842057620079257042614977981775527483267591241951759428230726404530127561866549516732) (76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76723481821143937015704763748075426240842057620079257042614977981775527483267591241951759428230726404530127561866549516732 : Int) * 76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 = (76723481821143937015704763748075426240842057620079257042614977981775527483267591241951759428230726404530127561866549516732 : Int) * 76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P07LogY ^ 2) * q11EdgeS002G012082P07LogH1)) = q11EdgeS002G012082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P07LogY ^ 2) 0 5 q11EdgeS002G012082P07LogH1 q11EdgeS002G012082P07LogH0 q11EdgeS002G012082P07LogH1_exact hBridge32
theorem q11EdgeS002G012082P07LogP0_exact : (q11EdgeS002G012082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P07LogP0 := by
  have hBridge1 : q11EdgeS002G012082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082P07LogP1_exact : (q11EdgeS002G012082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P07LogP1 := by
  have hBridge1 : q11EdgeS002G012082P07LogP1 = N3.frac (10041603680075265805081) (998608135229233805331225) := rfl
  have hBridge2 : q11EdgeS002G012082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt4 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge8 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge10 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10041603680075265805081 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 1 * 998608135229233805331225 := rfl
  have hBridge15 : (q11EdgeS002G012082P07LogP0 * (q11EdgeS002G012082P07LogY ^ 2)) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10041603680075265805081 : Int) * 998608135229233805331225 = (10041603680075265805081 : Int) * 998608135229233805331225 := rfl
  have hBridge19 : (q11EdgeS002G012082P07LogP0 * (q11EdgeS002G012082P07LogY ^ 2)) = q11EdgeS002G012082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P07LogY ^ 2) 0 q11EdgeS002G012082P07LogP0 q11EdgeS002G012082P07LogP1 q11EdgeS002G012082P07LogP0_exact hBridge19
theorem q11EdgeS002G012082P07LogP2_exact : (q11EdgeS002G012082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P07LogP2 := by
  have hBridge1 : q11EdgeS002G012082P07LogP2 = N3.frac (100833804467701121170564729537574491085416561) (997218207746007710694083446537383959231960000625) := rfl
  have hBridge2 : q11EdgeS002G012082P07LogP1 = N3.frac (10041603680075265805081) (998608135229233805331225) := rfl
  have hBridge3 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt4 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge8 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge10 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge9.trans hBridge8
  have hInt11 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (997218207746007710694083446537383959231960000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10041603680075265805081 : Int) * (10041603680075265805081 : Int) * (997218207746007710694083446537383959231960000625 : Int) = (100833804467701121170564729537574491085416561 : Int) * 998608135229233805331225 * 998608135229233805331225 := rfl
  have hBridge15 : (q11EdgeS002G012082P07LogP1 * (q11EdgeS002G012082P07LogY ^ 2)) = N3.frac (100833804467701121170564729537574491085416561) (997218207746007710694083446537383959231960000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997218207746007710694083446537383959231960000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997218207746007710694083446537383959231960000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100833804467701121170564729537574491085416561 : Int) * 997218207746007710694083446537383959231960000625 = (100833804467701121170564729537574491085416561 : Int) * 997218207746007710694083446537383959231960000625 := rfl
  have hBridge19 : (q11EdgeS002G012082P07LogP1 * (q11EdgeS002G012082P07LogY ^ 2)) = q11EdgeS002G012082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P07LogY ^ 2) 1 q11EdgeS002G012082P07LogP1 q11EdgeS002G012082P07LogP2 q11EdgeS002G012082P07LogP1_exact hBridge19
theorem q11EdgeS002G012082P07LogP3_exact : (q11EdgeS002G012082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P07LogP3 := by
  have hBridge1 : q11EdgeS002G012082P07LogP3 = N3.frac (1012533102018857356959110355348901595445514698182097215001915346441) (995830214853879438179039648023484546719469997918782154822677079332015625) := rfl
  have hBridge2 : q11EdgeS002G012082P07LogP2 = N3.frac (100833804467701121170564729537574491085416561) (997218207746007710694083446537383959231960000625) := rfl
  have hBridge3 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt4 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge8 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge10 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge9.trans hBridge8
  have hInt11 : (997218207746007710694083446537383959231960000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (995830214853879438179039648023484546719469997918782154822677079332015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100833804467701121170564729537574491085416561 : Int) * (10041603680075265805081 : Int) * (995830214853879438179039648023484546719469997918782154822677079332015625 : Int) = (1012533102018857356959110355348901595445514698182097215001915346441 : Int) * 997218207746007710694083446537383959231960000625 * 998608135229233805331225 := rfl
  have hBridge15 : (q11EdgeS002G012082P07LogP2 * (q11EdgeS002G012082P07LogY ^ 2)) = N3.frac (1012533102018857356959110355348901595445514698182097215001915346441) (995830214853879438179039648023484546719469997918782154822677079332015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (995830214853879438179039648023484546719469997918782154822677079332015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (995830214853879438179039648023484546719469997918782154822677079332015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012533102018857356959110355348901595445514698182097215001915346441 : Int) * 995830214853879438179039648023484546719469997918782154822677079332015625 = (1012533102018857356959110355348901595445514698182097215001915346441 : Int) * 995830214853879438179039648023484546719469997918782154822677079332015625 := rfl
  have hBridge19 : (q11EdgeS002G012082P07LogP2 * (q11EdgeS002G012082P07LogY ^ 2)) = q11EdgeS002G012082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P07LogY ^ 2) 2 q11EdgeS002G012082P07LogP2 q11EdgeS002G012082P07LogP3 q11EdgeS002G012082P07LogP2_exact hBridge19
theorem q11EdgeS002G012082P07LogP4_exact : (q11EdgeS002G012082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P07LogP4 := by
  have hBridge1 : q11EdgeS002G012082P07LogP4 = N3.frac (10167456123430582584130287759212865183676410705989688730910078623898547612386890893066721) (994444153860159792889584744543808086073986802229911973292175778275741155484815390639950000390625) := rfl
  have hBridge2 : q11EdgeS002G012082P07LogP3 = N3.frac (1012533102018857356959110355348901595445514698182097215001915346441) (995830214853879438179039648023484546719469997918782154822677079332015625) := rfl
  have hBridge3 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt4 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge8 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge10 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge9.trans hBridge8
  have hInt11 : (995830214853879438179039648023484546719469997918782154822677079332015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (994444153860159792889584744543808086073986802229911973292175778275741155484815390639950000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1012533102018857356959110355348901595445514698182097215001915346441 : Int) * (10041603680075265805081 : Int) * (994444153860159792889584744543808086073986802229911973292175778275741155484815390639950000390625 : Int) = (10167456123430582584130287759212865183676410705989688730910078623898547612386890893066721 : Int) * 995830214853879438179039648023484546719469997918782154822677079332015625 * 998608135229233805331225 := rfl
  have hBridge15 : (q11EdgeS002G012082P07LogP3 * (q11EdgeS002G012082P07LogY ^ 2)) = N3.frac (10167456123430582584130287759212865183676410705989688730910078623898547612386890893066721) (994444153860159792889584744543808086073986802229911973292175778275741155484815390639950000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (994444153860159792889584744543808086073986802229911973292175778275741155484815390639950000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (994444153860159792889584744543808086073986802229911973292175778275741155484815390639950000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10167456123430582584130287759212865183676410705989688730910078623898547612386890893066721 : Int) * 994444153860159792889584744543808086073986802229911973292175778275741155484815390639950000390625 = (10167456123430582584130287759212865183676410705989688730910078623898547612386890893066721 : Int) * 994444153860159792889584744543808086073986802229911973292175778275741155484815390639950000390625 := rfl
  have hBridge19 : (q11EdgeS002G012082P07LogP3 * (q11EdgeS002G012082P07LogY ^ 2)) = q11EdgeS002G012082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P07LogY ^ 2) 3 q11EdgeS002G012082P07LogP3 q11EdgeS002G012082P07LogP4 q11EdgeS002G012082P07LogP3_exact hBridge19
theorem q11EdgeS002G012082P07LogP5_exact : (q11EdgeS002G012082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P07LogP5 := by
  have hBridge1 : q11EdgeS002G012082P07LogP5 = N3.frac (102097564826044334072102353268182284454142277447359576393535896770045531888644149968490181750250453837113809401) (993060022075907439158209114767766501893846256361456576368270949057537814758121924492520142327746404098386893957509765625) := rfl
  have hBridge2 : q11EdgeS002G012082P07LogP4 = N3.frac (10167456123430582584130287759212865183676410705989688730910078623898547612386890893066721) (994444153860159792889584744543808086073986802229911973292175778275741155484815390639950000390625) := rfl
  have hBridge3 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt4 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge8 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge10 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge9.trans hBridge8
  have hInt11 : (994444153860159792889584744543808086073986802229911973292175778275741155484815390639950000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (993060022075907439158209114767766501893846256361456576368270949057537814758121924492520142327746404098386893957509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10167456123430582584130287759212865183676410705989688730910078623898547612386890893066721 : Int) * (10041603680075265805081 : Int) * (993060022075907439158209114767766501893846256361456576368270949057537814758121924492520142327746404098386893957509765625 : Int) = (102097564826044334072102353268182284454142277447359576393535896770045531888644149968490181750250453837113809401 : Int) * 994444153860159792889584744543808086073986802229911973292175778275741155484815390639950000390625 * 998608135229233805331225 := rfl
  have hBridge15 : (q11EdgeS002G012082P07LogP4 * (q11EdgeS002G012082P07LogY ^ 2)) = N3.frac (102097564826044334072102353268182284454142277447359576393535896770045531888644149968490181750250453837113809401) (993060022075907439158209114767766501893846256361456576368270949057537814758121924492520142327746404098386893957509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (993060022075907439158209114767766501893846256361456576368270949057537814758121924492520142327746404098386893957509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (993060022075907439158209114767766501893846256361456576368270949057537814758121924492520142327746404098386893957509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102097564826044334072102353268182284454142277447359576393535896770045531888644149968490181750250453837113809401 : Int) * 993060022075907439158209114767766501893846256361456576368270949057537814758121924492520142327746404098386893957509765625 = (102097564826044334072102353268182284454142277447359576393535896770045531888644149968490181750250453837113809401 : Int) * 993060022075907439158209114767766501893846256361456576368270949057537814758121924492520142327746404098386893957509765625 := rfl
  have hBridge19 : (q11EdgeS002G012082P07LogP4 * (q11EdgeS002G012082P07LogY ^ 2)) = q11EdgeS002G012082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P07LogY ^ 2) 4 q11EdgeS002G012082P07LogP4 q11EdgeS002G012082P07LogP5 q11EdgeS002G012082P07LogP4_exact hBridge19
theorem q11EdgeS002G012082P07LogP6_exact : (q11EdgeS002G012082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P07LogP6 := by
  have hBridge1 : q11EdgeS002G012082P07LogP6 = N3.frac (1025223282683929800275014190434974557206486295599889697733965577333143928535237231016688553496083112483908763141336192181989051366481) (991677816815923684033175740956374978470762398661465580631135498219523130318584713430058766878447416054612342112400221056568030224953125244140625) := rfl
  have hBridge2 : q11EdgeS002G012082P07LogP5 = N3.frac (102097564826044334072102353268182284454142277447359576393535896770045531888644149968490181750250453837113809401) (993060022075907439158209114767766501893846256361456576368270949057537814758121924492520142327746404098386893957509765625) := rfl
  have hBridge3 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hInt4 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge8 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge10 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge9.trans hBridge8
  have hInt11 : (993060022075907439158209114767766501893846256361456576368270949057537814758121924492520142327746404098386893957509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (991677816815923684033175740956374978470762398661465580631135498219523130318584713430058766878447416054612342112400221056568030224953125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102097564826044334072102353268182284454142277447359576393535896770045531888644149968490181750250453837113809401 : Int) * (10041603680075265805081 : Int) * (991677816815923684033175740956374978470762398661465580631135498219523130318584713430058766878447416054612342112400221056568030224953125244140625 : Int) = (1025223282683929800275014190434974557206486295599889697733965577333143928535237231016688553496083112483908763141336192181989051366481 : Int) * 993060022075907439158209114767766501893846256361456576368270949057537814758121924492520142327746404098386893957509765625 * 998608135229233805331225 := rfl
  have hBridge15 : (q11EdgeS002G012082P07LogP5 * (q11EdgeS002G012082P07LogY ^ 2)) = N3.frac (1025223282683929800275014190434974557206486295599889697733965577333143928535237231016688553496083112483908763141336192181989051366481) (991677816815923684033175740956374978470762398661465580631135498219523130318584713430058766878447416054612342112400221056568030224953125244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (991677816815923684033175740956374978470762398661465580631135498219523130318584713430058766878447416054612342112400221056568030224953125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (991677816815923684033175740956374978470762398661465580631135498219523130318584713430058766878447416054612342112400221056568030224953125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025223282683929800275014190434974557206486295599889697733965577333143928535237231016688553496083112483908763141336192181989051366481 : Int) * 991677816815923684033175740956374978470762398661465580631135498219523130318584713430058766878447416054612342112400221056568030224953125244140625 = (1025223282683929800275014190434974557206486295599889697733965577333143928535237231016688553496083112483908763141336192181989051366481 : Int) * 991677816815923684033175740956374978470762398661465580631135498219523130318584713430058766878447416054612342112400221056568030224953125244140625 := rfl
  have hBridge19 : (q11EdgeS002G012082P07LogP5 * (q11EdgeS002G012082P07LogY ^ 2)) = q11EdgeS002G012082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P07LogY ^ 2) 5 q11EdgeS002G012082P07LogP5 q11EdgeS002G012082P07LogP6 q11EdgeS002G012082P07LogP5_exact hBridge19
def q11EdgeS002G012082P07LogPositive : QI := ⟨((270433480035 : Rat) / 549755813888), ((67608370009 : Rat) / 137438953472)⟩
theorem q11EdgeS002G012082P07LogPositive_exact : logPos q11EdgeS002G012082P07LogArgument q11EdgeS002G012082P07LogK = q11EdgeS002G012082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082P07LogArgument q11EdgeS002G012082P07LogK q11EdgeS002G012082P07LogDown q11EdgeS002G012082P07LogUp q11EdgeS002G012082P07LogY q11EdgeS002G012082P07LogH0 q11EdgeS002G012082P07LogP6 q11EdgeS002G012082P07LogPositive
    q11EdgeS002G012082P07LogDown_exact q11EdgeS002G012082P07LogUp_exact q11EdgeS002G012082P07LogY_exact q11EdgeS002G012082P07LogH0_exact q11EdgeS002G012082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P07LogDown = N3.frac (449548011397) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G012082P07LogUp = N3.frac (899096022795) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082P07LogY = N3.frac (-100207802491) (999303825285) := rfl
  have hBridge7 : q11EdgeS002G012082P07LogH0 = N3.frac (76723481821143937015704763748075426240842057620079257042614977981775527483267591241951759428230726404530127561866549516732) (76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125) := rfl
  have hBridge8 : q11EdgeS002G012082P07LogP6 = N3.frac (1025223282683929800275014190434974557206486295599889697733965577333143928535237231016688553496083112483908763141336192181989051366481) (991677816815923684033175740956374978470762398661465580631135498219523130318584713430058766878447416054612342112400221056568030224953125244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (449548011397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449548011396 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (999303825285 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999303825284 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100207802491 : Int) * 1 < (0 : Int) * 999303825285 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100207802490 rfl
  have hBridge16 : q11EdgeS002G012082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G012082P07LogY) = N3.frac (100207802491) (999303825285) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100207802491) (999303825285))
  have hInt18 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100207802491 : Int) * (76723481821143937015704763748075426240842057620079257042614977981775527483267591241951759428230726404530127561866549516732 : Int) * (76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625 : Int) = (-7688291512755020628151886930834959194112939507518943705492382483756075855540621090474823302134091721122613590378558577272351755779412 : Int) * 999303825285 * 76465621699844872815182101837118020645826161739832156380356863077430411736375388185924050959236473115575790834728251953125 := rfl
  have hBridge22 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogH0) = N3.frac (-7688291512755020628151886930834959194112939507518943705492382483756075855540621090474823302134091721122613590378558577272351755779412) (76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7688291512755020628151886930834959194112939507518943705492382483756075855540621090474823302134091721122613590378558577272351755779412 : Int) * (76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625 : Int) = (-15376583025510041256303773861669918388225879015037887410984764967512151711081242180949646604268183442245227180757117154544703511558824 : Int) * 1 * 76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogH0)) = N3.frac (-15376583025510041256303773861669918388225879015037887410984764967512151711081242180949646604268183442245227180757117154544703511558824) (76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (991677816815923684033175740956374978470762398661465580631135498219523130318584713430058766878447416054612342112400221056568030224953125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (990987435794430036154982194784369760292692384512744718449057307943923770795899264857983239043982561485098035940694638334708036977633157116285426094970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100207802491 : Int) * (1025223282683929800275014190434974557206486295599889697733965577333143928535237231016688553496083112483908763141336192181989051366481 : Int) * (990987435794430036154982194784369760292692384512744718449057307943923770795899264857983239043982561485098035940694638334708036977633157116285426094970703125 : Int) = (102735372220365897805667699477330191807157759413571989191910912835592473298734871379550065693595984077908065752531117864002777186856781705704171 : Int) * 999303825285 * 991677816815923684033175740956374978470762398661465580631135498219523130318584713430058766878447416054612342112400221056568030224953125244140625 := rfl
  have hBridge32 : ((-q11EdgeS002G012082P07LogY) * q11EdgeS002G012082P07LogP6) = N3.frac (102735372220365897805667699477330191807157759413571989191910912835592473298734871379550065693595984077908065752531117864002777186856781705704171) (990987435794430036154982194784369760292692384512744718449057307943923770795899264857983239043982561485098035940694638334708036977633157116285426094970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (999303825285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100207802491 : Int) * (-100207802491 : Int) * (998608135229233805331225 : Int) = (10041603680075265805081 : Int) * 999303825285 * 999303825285 := rfl
  have hBridge37 : (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) = N3.frac (10041603680075265805081) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G012082P07LogY ^ 2) = (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogY) := pow_two q11EdgeS002G012082P07LogY
  have hBridge39 : (q11EdgeS002G012082P07LogY ^ 2) = N3.frac (10041603680075265805081) (998608135229233805331225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 998608135229233805331225 - (10041603680075265805081 : Int) * 1) * (998608135229233805331225 : Int) = (988566531549158539526144 : Int) * 1 * 998608135229233805331225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G012082P07LogY ^ 2)) = N3.frac (988566531549158539526144) (998608135229233805331225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (990987435794430036154982194784369760292692384512744718449057307943923770795899264857983239043982561485098035940694638334708036977633157116285426094970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (998608135229233805331225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (981022462817419998913303015697213651287817237881469581447654705707514209560361929324299864553270559054844339948943913035184702207105089657005670400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (988566531549158539526144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (102735372220365897805667699477330191807157759413571989191910912835592473298734871379550065693595984077908065752531117864002777186856781705704171 : Int) * 998608135229233805331225 * (981022462817419998913303015697213651287817237881469581447654705707514209560361929324299864553270559054844339948943913035184702207105089657005670400000000000 : Int) = (102735372220365897805667699477330191807157759413571989191910912835592473298734871379550065693595984077908065752531117864002777186856781705704171 : Int) * 990987435794430036154982194784369760292692384512744718449057307943923770795899264857983239043982561485098035940694638334708036977633157116285426094970703125 * (988566531549158539526144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G012082P07LogY) * q11EdgeS002G012082P07LogP6) / ((1 : Rat) - (q11EdgeS002G012082P07LogY ^ 2))) = N3.frac (102735372220365897805667699477330191807157759413571989191910912835592473298734871379550065693595984077908065752531117864002777186856781705704171) (981022462817419998913303015697213651287817237881469581447654705707514209560361929324299864553270559054844339948943913035184702207105089657005670400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (981022462817419998913303015697213651287817237881469581447654705707514209560361929324299864553270559054844339948943913035184702207105089657005670400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (490511231408709999456651507848606825643908618940734790723827352853757104780180964662149932276635279527422169974471956517592351103552544828502835200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (102735372220365897805667699477330191807157759413571989191910912835592473298734871379550065693595984077908065752531117864002777186856781705704171 : Int) * (490511231408709999456651507848606825643908618940734790723827352853757104780180964662149932276635279527422169974471956517592351103552544828502835200000000000 : Int) = (102735372220365897805667699477330191807157759413571989191910912835592473298734871379550065693595984077908065752531117864002777186856781705704171 : Int) * 1 * 981022462817419998913303015697213651287817237881469581447654705707514209560361929324299864553270559054844339948943913035184702207105089657005670400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G012082P07LogY) * q11EdgeS002G012082P07LogP6) / ((1 : Rat) - (q11EdgeS002G012082P07LogY ^ 2)))) = N3.frac (102735372220365897805667699477330191807157759413571989191910912835592473298734871379550065693595984077908065752531117864002777186856781705704171) (490511231408709999456651507848606825643908618940734790723827352853757104780180964662149932276635279527422169974471956517592351103552544828502835200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G012082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G012082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G012082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G012082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((899096022795 : Int) * 549755813888 - (449548011397 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G012082P07LogUp - q11EdgeS002G012082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899096022794 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (449548011397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (899096022794 : Int) = (1 : Int) * 1099511627776 * (449548011397 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G012082P07LogUp - q11EdgeS002G012082P07LogDown) / q11EdgeS002G012082P07LogDown) = N3.frac (1) (899096022794) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (490511231408709999456651507848606825643908618940734790723827352853757104780180964662149932276635279527422169974471956517592351103552544828502835200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7553872963694133991632433220868545114916192731687315777146941233947859413614786855797108957060183304722301417606868130370922206994709190358943662080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15376583025510041256303773861669918388225879015037887410984764967512151711081242180949646604268183442245227180757117154544703511558824 : Int) * 490511231408709999456651507848606825643908618940734790723827352853757104780180964662149932276635279527422169974471956517592351103552544828502835200000000000 - (102735372220365897805667699477330191807157759413571989191910912835592473298734871379550065693595984077908065752531117864002777186856781705704171 : Int) * 76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625) * (7553872963694133991632433220868545114916192731687315777146941233947859413614786855797108957060183304722301417606868130370922206994709190358943662080000000000 : Int) = (-1520077534862194911492463084241703805463881058886181954873915265287035011272850296035071021572038925710861451321943004849907840723016071056290182916642033699 : Int) * 76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625 * 490511231408709999456651507848606825643908618940734790723827352853757104780180964662149932276635279527422169974471956517592351103552544828502835200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P07LogY) * q11EdgeS002G012082P07LogP6) / ((1 : Rat) - (q11EdgeS002G012082P07LogY ^ 2))))) = N3.frac (-1520077534862194911492463084241703805463881058886181954873915265287035011272850296035071021572038925710861451321943004849907840723016071056290182916642033699) (7553872963694133991632433220868545114916192731687315777146941233947859413614786855797108957060183304722301417606868130370922206994709190358943662080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G012082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7553872963694133991632433220868545114916192731687315777146941233947859413614786855797108957060183304722301417606868130370922206994709190358943662080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (368841453305377636310177403362721929439267223226919715681002989938860322930409514443218210793954262925893623906585357928267685888413534685495296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1520077534862194911492463084241703805463881058886181954873915265287035011272850296035071021572038925710861451321943004849907840723016071056290182916642033699 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7553872963694133991632433220868545114916192731687315777146941233947859413614786855797108957060183304722301417606868130370922206994709190358943662080000000000) * (368841453305377636310177403362721929439267223226919715681002989938860322930409514443218210793954262925893623906585357928267685888413534685495296000000000000000000000 : Int) = (181438877550312118227642786359088159200921936780944774364905077635662784913512829256011216434706296746855906574986652973182849022441660612128113452658943498909018057 : Int) * 7553872963694133991632433220868545114916192731687315777146941233947859413614786855797108957060183304722301417606868130370922206994709190358943662080000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P07LogY) * q11EdgeS002G012082P07LogP6) / ((1 : Rat) - (q11EdgeS002G012082P07LogY ^ 2))))) + ((q11EdgeS002G012082P07LogK : Rat) * L2.lo)) = N3.frac (181438877550312118227642786359088159200921936780944774364905077635662784913512829256011216434706296746855906574986652973182849022441660612128113452658943498909018057) (368841453305377636310177403362721929439267223226919715681002989938860322930409514443218210793954262925893623906585357928267685888413534685495296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (490511231408709999456651507848606825643908618940734790723827352853757104780180964662149932276635279527422169974471956517592351103552544828502835200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12589788272823556652720722034780908524860321219478859628578235389913099022691311426328514928433638841203835696011446883951537011657848650598239436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15376583025510041256303773861669918388225879015037887410984764967512151711081242180949646604268183442245227180757117154544703511558824 : Int) * 490511231408709999456651507848606825643908618940734790723827352853757104780180964662149932276635279527422169974471956517592351103552544828502835200000000000 + (102735372220365897805667699477330191807157759413571989191910912835592473298734871379550065693595984077908065752531117864002777186856781705704171 : Int) * 76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625) * (12589788272823556652720722034780908524860321219478859628578235389913099022691311426328514928433638841203835696011446883951537011657848650598239436800000000000 : Int) = (-2533462558098384436713459690982148733866632148297535826473295413366540258595856746429116645889247972812497825020572394041216470488007975864891656733510575387 : Int) * 76412388267450685495305781189698464031381689595743384824740932706679187596552484394920700916048281187286949696482985400219085009765625 * 490511231408709999456651507848606825643908618940734790723827352853757104780180964662149932276635279527422169974471956517592351103552544828502835200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P07LogY) * q11EdgeS002G012082P07LogP6) / ((1 : Rat) - (q11EdgeS002G012082P07LogY ^ 2))))) = N3.frac (-2533462558098384436713459690982148733866632148297535826473295413366540258595856746429116645889247972812497825020572394041216470488007975864891656733510575387) (12589788272823556652720722034780908524860321219478859628578235389913099022691311426328514928433638841203835696011446883951537011657848650598239436800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12589788272823556652720722034780908524860321219478859628578235389913099022691311426328514928433638841203835696011446883951537011657848650598239436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899096022794 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12589788272823556652720722034780908524860321219478859628578235389913099022691311426328514928433638841203835696011446883951537011657848650598239436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2533462558098384436713459690982148733866632148297535826473295413366540258595856746429116645889247972812497825020572394041216470488007975864891656733510575387 : Int) * 899096022794 + (1 : Int) * 12589788272823556652720722034780908524860321219478859628578235389913099022691311426328514928433638841203835696011446883951537011657848650598239436800000000000) * (12589788272823556652720722034780908524860321219478859628578235389913099022691311426328514928433638841203835696011446883951537011657848650598239436800000000000 : Int) = (-2533462558084381718479093619707690285152840708292577248360999251291634445362887194578832197342101956430723975025632255378219497751394154367206869533510575387 : Int) * 12589788272823556652720722034780908524860321219478859628578235389913099022691311426328514928433638841203835696011446883951537011657848650598239436800000000000 * 899096022794 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P07LogY) * q11EdgeS002G012082P07LogP6) / ((1 : Rat) - (q11EdgeS002G012082P07LogY ^ 2))))) + ((q11EdgeS002G012082P07LogUp - q11EdgeS002G012082P07LogDown) / q11EdgeS002G012082P07LogDown)) = N3.frac (-2533462558084381718479093619707690285152840708292577248360999251291634445362887194578832197342101956430723975025632255378219497751394154367206869533510575387) (12589788272823556652720722034780908524860321219478859628578235389913099022691311426328514928433638841203835696011446883951537011657848650598239436800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G012082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12589788272823556652720722034780908524860321219478859628578235389913099022691311426328514928433638841203835696011446883951537011657848650598239436800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (122947151101792545436725801120907309813089074408973238560334329979620107643469838147739403597984754308631207968861785976089228629471178228498432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2533462558084381718479093619707690285152840708292577248360999251291634445362887194578832197342101956430723975025632255378219497751394154367206869533510575387 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12589788272823556652720722034780908524860321219478859628578235389913099022691311426328514928433638841203835696011446883951537011657848650598239436800000000000) * (122947151101792545436725801120907309813089074408973238560334329979620107643469838147739403597984754308631207968861785976089228629471178228498432000000000000000000000 : Int) = (60479625850292286160720785319253080546853683795658416828865362910516202715836713276120268150442342058656138377593595179337291527822129816125012156803150399004160701 : Int) * 12589788272823556652720722034780908524860321219478859628578235389913099022691311426328514928433638841203835696011446883951537011657848650598239436800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P07LogY) * q11EdgeS002G012082P07LogP6) / ((1 : Rat) - (q11EdgeS002G012082P07LogY ^ 2))))) + ((q11EdgeS002G012082P07LogUp - q11EdgeS002G012082P07LogDown) / q11EdgeS002G012082P07LogDown)) + ((q11EdgeS002G012082P07LogK : Rat) * L2.hi)) = N3.frac (60479625850292286160720785319253080546853683795658416828865362910516202715836713276120268150442342058656138377593595179337291527822129816125012156803150399004160701) (122947151101792545436725801120907309813089074408973238560334329979620107643469838147739403597984754308631207968861785976089228629471178228498432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (368841453305377636310177403362721929439267223226919715681002989938860322930409514443218210793954262925893623906585357928267685888413534685495296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (540866960070 : Int) * 368841453305377636310177403362721929439267223226919715681002989938860322930409514443218210793954262925893623906585357928267685888413534685495296000000000000000000000 ≤ (181438877550312118227642786359088159200921936780944774364905077635662784913512829256011216434706296746855906574986652973182849022441660612128113452658943498909018057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113564914886376389943624837551607434788991990785021502103064085172758036427855315247260233266843197833055619383288016670214873250182319980207761849867323977846751232 rfl
  have hInt115 : (181438877550312118227642786359088159200921936780944774364905077635662784913512829256011216434706296746855906574986652973182849022441660612128113452658943498909018057 : Int) * 1099511627776 < ((540866960070 : Int)+1) * 368841453305377636310177403362721929439267223226919715681002989938860322930409514443218210793954262925893623906585357928267685888413534685495296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255276538419001246366552565811114494650275232441898213577938904766102286502554199195957977527111065092838004523297341258052812638231214705287534150132676022153248767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P07LogY) * q11EdgeS002G012082P07LogP6) / ((1 : Rat) - (q11EdgeS002G012082P07LogY ^ 2))))) + ((q11EdgeS002G012082P07LogK : Rat) * L2.lo))) = N3.frac (540866960070) 1099511627776 := root129_rdn_cert (540866960070 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (122947151101792545436725801120907309813089074408973238560334329979620107643469838147739403597984754308631207968861785976089228629471178228498432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((540866960072 : Int)-1) * 122947151101792545436725801120907309813089074408973238560334329979620107643469838147739403597984754308631207968861785976089228629471178228498432000000000000000000000 < (60479625850292286160720785319253080546853683795658416828865362910516202715836713276120268150442342058656138377593595179337291527822129816125012156803150399004160701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121887312699481087971737444605459223941903504660961619388920071962693734702585179293894526633616807443372954577931466825386137564209754404311775614008621753199230975 rfl
  have hInt119 : (60479625850292286160720785319253080546853683795658416828865362910516202715836713276120268150442342058656138377593595179337291527822129816125012156803150399004160701 : Int) * 1099511627776 ≤ (540866960072 : Int) * 122947151101792545436725801120907309813089074408973238560334329979620107643469838147739403597984754308631207968861785976089228629471178228498432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1059838402311457464988356515448085871185569748011619171414258016926372940884658853844876964367946865258253390930319150703091065261423824186656385991378246800769024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P07LogY) * q11EdgeS002G012082P07LogP6) / ((1 : Rat) - (q11EdgeS002G012082P07LogY ^ 2))))) + ((q11EdgeS002G012082P07LogUp - q11EdgeS002G012082P07LogDown) / q11EdgeS002G012082P07LogDown)) + ((q11EdgeS002G012082P07LogK : Rat) * L2.hi))) = N3.frac (540866960072) 1099511627776 := root129_rup_cert (540866960072 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G012082P07LogPositive.lo = N3.frac (270433480035) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G012082P07LogPositive.hi = N3.frac (67608370009) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (540866960070 : Int) * 549755813888 = (270433480035 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P07LogY) * q11EdgeS002G012082P07LogP6) / ((1 : Rat) - (q11EdgeS002G012082P07LogY ^ 2))))) + ((q11EdgeS002G012082P07LogK : Rat) * L2.lo))) = q11EdgeS002G012082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (540866960072 : Int) * 137438953472 = (67608370009 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G012082P07LogY * q11EdgeS002G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P07LogY) * q11EdgeS002G012082P07LogP6) / ((1 : Rat) - (q11EdgeS002G012082P07LogY ^ 2))))) + ((q11EdgeS002G012082P07LogUp - q11EdgeS002G012082P07LogDown) / q11EdgeS002G012082P07LogDown)) + ((q11EdgeS002G012082P07LogK : Rat) * L2.hi))) = q11EdgeS002G012082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G012082P07LogValue : QI := ⟨((270433480035 : Rat) / 549755813888), ((67608370009 : Rat) / 137438953472)⟩
theorem q11EdgeS002G012082P07LogValue_exact : logI q11EdgeS002G012082P07LogArgument = q11EdgeS002G012082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082P07LogArgument q11EdgeS002G012082P07LogK q11EdgeS002G012082P07LogPositive q11EdgeS002G012082P07LogValue q11EdgeS002G012082P07LogK_exact q11EdgeS002G012082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P07LogArgument = N3.frac (40332203031365911207316778411968942355209) (24661284825283316616645395751984375390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24661284825283316616645395751984375390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24661284825283316616645395751984375390624 rfl
  have hInt7 : (0 : Int) * 24661284825283316616645395751984375390625 < (40332203031365911207316778411968942355209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40332203031365911207316778411968942355208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P07LogPositive.lo = N3.frac (270433480035) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G012082P07LogPositive.hi = N3.frac (67608370009) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G012082P07LogValue.lo = N3.frac (270433480035) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G012082P07LogValue.hi = N3.frac (67608370009) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (270433480035 : Int) * 549755813888 = (270433480035 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G012082P07LogPositive.lo = q11EdgeS002G012082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67608370009 : Int) * 137438953472 = (67608370009 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G012082P07LogPositive.hi = q11EdgeS002G012082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082P07AtanMagnitude : Rat := ((199212465739521724547 : Rat) / 25428262334375000000)
def q11EdgeS002G012082P07AtanReduced : Rat := ((25428262334375000000 : Rat) / 199212465739521724547)
def q11EdgeS002G012082P07AtanRatio : Rat := ((-5735259788354219091 : Rat) / 48369301487791876364)
def q11EdgeS002G012082P07AtanDown : Rat := ((-65185816537 : Rat) / 549755813888)
def q11EdgeS002G012082P07AtanUp : Rat := ((-130371633073 : Rat) / 1099511627776)
def q11EdgeS002G012082P07AtanIndex : Nat := 1
theorem q11EdgeS002G012082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082P07AtanArgument = q11EdgeS002G012082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082P07AtanArgument = N3.frac (199212465739521724547) (25428262334375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25428262334375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25428262334374999999 rfl
  have hInt5 : (0 : Int) * 25428262334375000000 ≤ (199212465739521724547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199212465739521724547 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082P07AtanMagnitude = N3.frac (199212465739521724547) (25428262334375000000) := rfl
  have hInt8 : (25428262334375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25428262334375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199212465739521724547 : Int) * 25428262334375000000 = (199212465739521724547 : Int) * 25428262334375000000 := rfl
  have hBridge11 : q11EdgeS002G012082P07AtanArgument = q11EdgeS002G012082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082P07AtanMagnitude = q11EdgeS002G012082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G012082P07AtanMagnitude = N3.frac (199212465739521724547) (25428262334375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25428262334375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25428262334374999999 rfl
  have hInt5 : (1 : Int) * 25428262334375000000 < (199212465739521724547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173784203405146724546 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25428262334375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199212465739521724547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199212465739521724547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25428262334375000000 * (199212465739521724547 : Int) = (25428262334375000000 : Int) * 1 * (199212465739521724547 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082P07AtanMagnitude) = N3.frac (25428262334375000000) (199212465739521724547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082P07AtanReduced = N3.frac (25428262334375000000) (199212465739521724547) := rfl
  have hInt14 : (199212465739521724547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199212465739521724547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25428262334375000000 : Int) * 199212465739521724547 = (25428262334375000000 : Int) * 199212465739521724547 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082P07AtanMagnitude) = q11EdgeS002G012082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082P07AtanIndex_exact : atIdx q11EdgeS002G012082P07AtanReduced = q11EdgeS002G012082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G012082P07AtanReduced = N3.frac (25428262334375000000) (199212465739521724547) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (199212465739521724547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199212465739521724546 rfl
  have hInt12 : (1 : Int) * 199212465739521724547 ≤ (25428262334375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4213632935478275453 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G012082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (199212465739521724547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199212465739521724546 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (25428262334375000000 : Int) * 8 < (3 : Int) * 199212465739521724547 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394211298543565173640 rfl
  have hBridge25 : q11EdgeS002G012082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G012082P07AtanIndex]
theorem q11EdgeS002G012082P07AtanRatio_exact : (q11EdgeS002G012082P07AtanReduced - (q11EdgeS002G012082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082P07AtanReduced * ((q11EdgeS002G012082P07AtanIndex : Rat) / 4)) = q11EdgeS002G012082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G012082P07AtanReduced = N3.frac (25428262334375000000) (199212465739521724547) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G012082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G012082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G012082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199212465739521724547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (796849862958086898188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25428262334375000000 : Int) * 4 - (1 : Int) * 199212465739521724547) * (796849862958086898188 : Int) = (-97499416402021724547 : Int) * 199212465739521724547 * 4 := rfl
  have hBridge16 : (q11EdgeS002G012082P07AtanReduced - ((q11EdgeS002G012082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-97499416402021724547) (796849862958086898188) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199212465739521724547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (199212465739521724547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25428262334375000000 : Int) * (1 : Int) * (199212465739521724547 : Int) = (6357065583593750000 : Int) * 199212465739521724547 * 4 := rfl
  have hBridge22 : (q11EdgeS002G012082P07AtanReduced * ((q11EdgeS002G012082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (6357065583593750000) (199212465739521724547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (199212465739521724547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199212465739521724547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 199212465739521724547 + (6357065583593750000 : Int) * 1) * (199212465739521724547 : Int) = (205569531323115474547 : Int) * 1 * 199212465739521724547 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082P07AtanReduced * ((q11EdgeS002G012082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (205569531323115474547) (199212465739521724547) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (796849862958086898188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (199212465739521724547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48369301487791876364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205569531323115474547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-97499416402021724547 : Int) * 199212465739521724547 * (48369301487791876364 : Int) = (-5735259788354219091 : Int) * 796849862958086898188 * (205569531323115474547 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P07AtanReduced - ((q11EdgeS002G012082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P07AtanReduced * ((q11EdgeS002G012082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5735259788354219091) (48369301487791876364) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082P07AtanRatio = N3.frac (-5735259788354219091) (48369301487791876364) := rfl
  have hInt35 : (48369301487791876364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (48369301487791876364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5735259788354219091 : Int) * 48369301487791876364 = (-5735259788354219091 : Int) * 48369301487791876364 := rfl
  have hBridge38 : ((q11EdgeS002G012082P07AtanReduced - ((q11EdgeS002G012082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P07AtanReduced * ((q11EdgeS002G012082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082P07AtanDown_exact : rdn q11EdgeS002G012082P07AtanRatio = q11EdgeS002G012082P07AtanDown := by
  have hBridge1 : q11EdgeS002G012082P07AtanRatio = N3.frac (-5735259788354219091) (48369301487791876364) := rfl
  have hInt2 : 0 < (48369301487791876364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-130371633074 : Int) * 48369301487791876364 ≤ (-5735259788354219091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 500114982636191320 rfl
  have hInt4 : (-5735259788354219091 : Int) * 1099511627776 < ((-130371633074 : Int)+1) * 48369301487791876364 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47869186505155685043 rfl
  have hBridge5 : (rdn q11EdgeS002G012082P07AtanRatio) = N3.frac (-130371633074) 1099511627776 := root129_rdn_cert (-130371633074 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130371633074 : Int) * 549755813888 = (-65185816537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082P07AtanRatio) = q11EdgeS002G012082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082P07AtanUp_exact : rup q11EdgeS002G012082P07AtanRatio = q11EdgeS002G012082P07AtanUp := by
  have hBridge1 : q11EdgeS002G012082P07AtanRatio = N3.frac (-5735259788354219091) (48369301487791876364) := rfl
  have hInt2 : 0 < (48369301487791876364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-130371633073 : Int)-1) * 48369301487791876364 < (-5735259788354219091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500114982636191319 rfl
  have hInt4 : (-5735259788354219091 : Int) * 1099511627776 ≤ (-130371633073 : Int) * 48369301487791876364 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47869186505155685044 rfl
  have hBridge5 : (rup q11EdgeS002G012082P07AtanRatio) = N3.frac (-130371633073) 1099511627776 := root129_rup_cert (-130371633073 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P07AtanUp = N3.frac (-130371633073) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130371633073 : Int) * 1099511627776 = (-130371633073 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082P07AtanRatio) = q11EdgeS002G012082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082P07AtanH0 : Rat := ((8697181561472512674285372573458970379483955645049507619843806779624014931941922432614850671720989504503345656382030399797 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G012082P07AtanH1 : Rat := ((9556486333747288130541504908861438921636353250676786753542313011821621370530622033368729818389627 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G012082P07AtanH2 : Rat := ((18941589606318142960061993516566904747841167601755865795946821162407924437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G012082P07AtanH3 : Rat := ((8945292475923819737377503756796089814071534775135 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G012082P07AtanH4 : Rat := ((3286303287841871426390663 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G012082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P07AtanP1 : Rat := ((4249190677595422672369 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G012082P07AtanP2 : Rat := ((18055621414563847265964088766397041516072161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G012082P07AtanP3 : Rat := ((76721778192956978177729095358649031720949831207638122366864819409 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G012082P07AtanP4 : Rat := ((326005464666056584935451032710445710701908929317061760331698529696371532081677359209921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G012082P07AtanP5 : Rat := ((1385259381304171604040538190950484035691984967004334886478290263404148889262351481071543549907330916277372849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G012082P07AtanP6 : Rat := ((5886231249089288923837547823974825100964459782104766085417299716671103575111660575192897190266298323565268152497615515998183109281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G012082P07AtanH6_exact : hsum (-q11EdgeS002G012082P07AtanDown ^ 2) 6 0 = q11EdgeS002G012082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge8 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (-4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082P07AtanH5_exact : hsum (-q11EdgeS002G012082P07AtanDown ^ 2) 5 1 = q11EdgeS002G012082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge8 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (-4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4249190677595422672369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH6)) = q11EdgeS002G012082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P07AtanDown ^ 2) 5 0 q11EdgeS002G012082P07AtanH6 q11EdgeS002G012082P07AtanH5 q11EdgeS002G012082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5187269d3209616f : q11EdgeS002G012082P07AtanH4 = N3.frac (3286303287841871426390663) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanH4_exact : hsum (-q11EdgeS002G012082P07AtanDown ^ 2) 4 2 = q11EdgeS002G012082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge8 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (-4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P07AtanH4 = N3.frac (3286303287841871426390663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5187269d3209616f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4249190677595422672369 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4249190677595422672369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH5) = N3.frac (-4249190677595422672369) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4249190677595422672369 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3286303287841871426390663 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH5)) = N3.frac (3286303287841871426390663) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3286303287841871426390663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3286303287841871426390663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH5)) = q11EdgeS002G012082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P07AtanDown ^ 2) 4 1 q11EdgeS002G012082P07AtanH5 q11EdgeS002G012082P07AtanH4 q11EdgeS002G012082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0ae976f9198cb1fd : q11EdgeS002G012082P07AtanH3 = N3.frac (8945292475923819737377503756796089814071534775135) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanH3_exact : hsum (-q11EdgeS002G012082P07AtanDown ^ 2) 3 3 = q11EdgeS002G012082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge8 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (-4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P07AtanH3 = N3.frac (8945292475923819737377503756796089814071534775135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ae976f9198cb1fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P07AtanH4 = N3.frac (3286303287841871426390663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5187269d3209616f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4249190677595422672369 : Int) * (3286303287841871426390663 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-13964129294448867001113735090844481435649690647 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH4) = N3.frac (-13964129294448867001113735090844481435649690647) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-13964129294448867001113735090844481435649690647 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8945292475923819737377503756796089814071534775135 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH4)) = N3.frac (8945292475923819737377503756796089814071534775135) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8945292475923819737377503756796089814071534775135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8945292475923819737377503756796089814071534775135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH4)) = q11EdgeS002G012082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P07AtanDown ^ 2) 3 2 q11EdgeS002G012082P07AtanH4 q11EdgeS002G012082P07AtanH3 q11EdgeS002G012082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_188f34bb342ee567 : q11EdgeS002G012082P07AtanH2 = N3.frac (18941589606318142960061993516566904747841167601755865795946821162407924437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanH2_exact : hsum (-q11EdgeS002G012082P07AtanDown ^ 2) 2 4 = q11EdgeS002G012082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge8 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (-4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P07AtanH2 = N3.frac (18941589606318142960061993516566904747841167601755865795946821162407924437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_188f34bb342ee567
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P07AtanH3 = N3.frac (8945292475923819737377503756796089814071534775135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ae976f9198cb1fd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4249190677595422672369 : Int) * (8945292475923819737377503756796089814071534775135 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-38010253397059971741429946733001961270661293820089146992739197192744815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH3) = N3.frac (-38010253397059971741429946733001961270661293820089146992739197192744815) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-38010253397059971741429946733001961270661293820089146992739197192744815 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18941589606318142960061993516566904747841167601755865795946821162407924437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH3)) = N3.frac (18941589606318142960061993516566904747841167601755865795946821162407924437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18941589606318142960061993516566904747841167601755865795946821162407924437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18941589606318142960061993516566904747841167601755865795946821162407924437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH3)) = q11EdgeS002G012082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P07AtanDown ^ 2) 2 3 q11EdgeS002G012082P07AtanH3 q11EdgeS002G012082P07AtanH2 q11EdgeS002G012082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e7fbe067a101d46 : q11EdgeS002G012082P07AtanH1 = N3.frac (9556486333747288130541504908861438921636353250676786753542313011821621370530622033368729818389627) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanH1_exact : hsum (-q11EdgeS002G012082P07AtanDown ^ 2) 1 5 = q11EdgeS002G012082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge8 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (-4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P07AtanH1 = N3.frac (9556486333747288130541504908861438921636353250676786753542313011821621370530622033368729818389627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e7fbe067a101d46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P07AtanH2 = N3.frac (18941589606318142960061993516566904747841167601755865795946821162407924437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_188f34bb342ee567
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4249190677595422672369 : Int) * (18941589606318142960061993516566904747841167601755865795946821162407924437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-80486425974005405264159429520720032918817543549517735867191117220034032893752323180181159781253 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH2) = N3.frac (-80486425974005405264159429520720032918817543549517735867191117220034032893752323180181159781253) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-80486425974005405264159429520720032918817543549517735867191117220034032893752323180181159781253 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9556486333747288130541504908861438921636353250676786753542313011821621370530622033368729818389627 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH2)) = N3.frac (9556486333747288130541504908861438921636353250676786753542313011821621370530622033368729818389627) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9556486333747288130541504908861438921636353250676786753542313011821621370530622033368729818389627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9556486333747288130541504908861438921636353250676786753542313011821621370530622033368729818389627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH2)) = q11EdgeS002G012082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P07AtanDown ^ 2) 1 4 q11EdgeS002G012082P07AtanH2 q11EdgeS002G012082P07AtanH1 q11EdgeS002G012082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dfbb9634326ab641 : q11EdgeS002G012082P07AtanH0 = N3.frac (8697181561472512674285372573458970379483955645049507619843806779624014931941922432614850671720989504503345656382030399797) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanH0_exact : hsum (-q11EdgeS002G012082P07AtanDown ^ 2) 0 6 = q11EdgeS002G012082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge8 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (-4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P07AtanH0 = N3.frac (8697181561472512674285372573458970379483955645049507619843806779624014931941922432614850671720989504503345656382030399797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dfbb9634326ab641
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P07AtanH1 = N3.frac (9556486333747288130541504908861438921636353250676786753542313011821621370530622033368729818389627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e7fbe067a101d46
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4249190677595422672369 : Int) * (9556486333747288130541504908861438921636353250676786753542313011821621370530622033368729818389627 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-40607332639927035829627359148877417930527335568909833240406765701516328105298992572377012962289388001932166748409116363 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH1) = N3.frac (-40607332639927035829627359148877417930527335568909833240406765701516328105298992572377012962289388001932166748409116363) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-40607332639927035829627359148877417930527335568909833240406765701516328105298992572377012962289388001932166748409116363 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8697181561472512674285372573458970379483955645049507619843806779624014931941922432614850671720989504503345656382030399797 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH1)) = N3.frac (8697181561472512674285372573458970379483955645049507619843806779624014931941922432614850671720989504503345656382030399797) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8697181561472512674285372573458970379483955645049507619843806779624014931941922432614850671720989504503345656382030399797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8697181561472512674285372573458970379483955645049507619843806779624014931941922432614850671720989504503345656382030399797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P07AtanDown ^ 2)) * q11EdgeS002G012082P07AtanH1)) = q11EdgeS002G012082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P07AtanDown ^ 2) 0 5 q11EdgeS002G012082P07AtanH1 q11EdgeS002G012082P07AtanH0 q11EdgeS002G012082P07AtanH1_exact hBridge33
theorem q11EdgeS002G012082P07AtanP0_exact : (q11EdgeS002G012082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G012082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a56d5b733e56cc39 : q11EdgeS002G012082P07AtanP1 = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanP1_exact : (q11EdgeS002G012082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G012082P07AtanP1 = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a56d5b733e56cc39
  have hBridge2 : q11EdgeS002G012082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge10 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4249190677595422672369 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P07AtanP0 * (q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4249190677595422672369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4249190677595422672369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P07AtanP0 * (q11EdgeS002G012082P07AtanDown ^ 2)) = q11EdgeS002G012082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P07AtanDown ^ 2) 0 q11EdgeS002G012082P07AtanP0 q11EdgeS002G012082P07AtanP1 q11EdgeS002G012082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_31718db5837d8cab : q11EdgeS002G012082P07AtanP2 = N3.frac (18055621414563847265964088766397041516072161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanP2_exact : (q11EdgeS002G012082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G012082P07AtanP2 = N3.frac (18055621414563847265964088766397041516072161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_31718db5837d8cab
  have hBridge2 : q11EdgeS002G012082P07AtanP1 = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a56d5b733e56cc39
  have hBridge3 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge10 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4249190677595422672369 : Int) * (4249190677595422672369 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (18055621414563847265964088766397041516072161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P07AtanP1 * (q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (18055621414563847265964088766397041516072161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18055621414563847265964088766397041516072161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (18055621414563847265964088766397041516072161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P07AtanP1 * (q11EdgeS002G012082P07AtanDown ^ 2)) = q11EdgeS002G012082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P07AtanDown ^ 2) 1 q11EdgeS002G012082P07AtanP1 q11EdgeS002G012082P07AtanP2 q11EdgeS002G012082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6bd7550687935d27 : q11EdgeS002G012082P07AtanP3 = N3.frac (76721778192956978177729095358649031720949831207638122366864819409) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanP3_exact : (q11EdgeS002G012082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G012082P07AtanP3 = N3.frac (76721778192956978177729095358649031720949831207638122366864819409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6bd7550687935d27
  have hBridge2 : q11EdgeS002G012082P07AtanP2 = N3.frac (18055621414563847265964088766397041516072161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_31718db5837d8cab
  have hBridge3 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge10 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18055621414563847265964088766397041516072161 : Int) * (4249190677595422672369 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (76721778192956978177729095358649031720949831207638122366864819409 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P07AtanP2 * (q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (76721778192956978177729095358649031720949831207638122366864819409) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76721778192956978177729095358649031720949831207638122366864819409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (76721778192956978177729095358649031720949831207638122366864819409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P07AtanP2 * (q11EdgeS002G012082P07AtanDown ^ 2)) = q11EdgeS002G012082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P07AtanDown ^ 2) 2 q11EdgeS002G012082P07AtanP2 q11EdgeS002G012082P07AtanP3 q11EdgeS002G012082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b6b6db52c0eaf5db : q11EdgeS002G012082P07AtanP4 = N3.frac (326005464666056584935451032710445710701908929317061760331698529696371532081677359209921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanP4_exact : (q11EdgeS002G012082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G012082P07AtanP4 = N3.frac (326005464666056584935451032710445710701908929317061760331698529696371532081677359209921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b6b6db52c0eaf5db
  have hBridge2 : q11EdgeS002G012082P07AtanP3 = N3.frac (76721778192956978177729095358649031720949831207638122366864819409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6bd7550687935d27
  have hBridge3 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge10 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76721778192956978177729095358649031720949831207638122366864819409 : Int) * (4249190677595422672369 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (326005464666056584935451032710445710701908929317061760331698529696371532081677359209921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P07AtanP3 * (q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (326005464666056584935451032710445710701908929317061760331698529696371532081677359209921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (326005464666056584935451032710445710701908929317061760331698529696371532081677359209921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (326005464666056584935451032710445710701908929317061760331698529696371532081677359209921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P07AtanP3 * (q11EdgeS002G012082P07AtanDown ^ 2)) = q11EdgeS002G012082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P07AtanDown ^ 2) 3 q11EdgeS002G012082P07AtanP3 q11EdgeS002G012082P07AtanP4 q11EdgeS002G012082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bd8504cace00ba52 : q11EdgeS002G012082P07AtanP5 = N3.frac (1385259381304171604040538190950484035691984967004334886478290263404148889262351481071543549907330916277372849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanP5_exact : (q11EdgeS002G012082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G012082P07AtanP5 = N3.frac (1385259381304171604040538190950484035691984967004334886478290263404148889262351481071543549907330916277372849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd8504cace00ba52
  have hBridge2 : q11EdgeS002G012082P07AtanP4 = N3.frac (326005464666056584935451032710445710701908929317061760331698529696371532081677359209921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b6b6db52c0eaf5db
  have hBridge3 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge10 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (326005464666056584935451032710445710701908929317061760331698529696371532081677359209921 : Int) * (4249190677595422672369 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1385259381304171604040538190950484035691984967004334886478290263404148889262351481071543549907330916277372849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P07AtanP4 * (q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (1385259381304171604040538190950484035691984967004334886478290263404148889262351481071543549907330916277372849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1385259381304171604040538190950484035691984967004334886478290263404148889262351481071543549907330916277372849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1385259381304171604040538190950484035691984967004334886478290263404148889262351481071543549907330916277372849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P07AtanP4 * (q11EdgeS002G012082P07AtanDown ^ 2)) = q11EdgeS002G012082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P07AtanDown ^ 2) 4 q11EdgeS002G012082P07AtanP4 q11EdgeS002G012082P07AtanP5 q11EdgeS002G012082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_de744083e09da361 : q11EdgeS002G012082P07AtanP6 = N3.frac (5886231249089288923837547823974825100964459782104766085417299716671103575111660575192897190266298323565268152497615515998183109281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanP6_exact : (q11EdgeS002G012082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G012082P07AtanP6 = N3.frac (5886231249089288923837547823974825100964459782104766085417299716671103575111660575192897190266298323565268152497615515998183109281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_de744083e09da361
  have hBridge2 : q11EdgeS002G012082P07AtanP5 = N3.frac (1385259381304171604040538190950484035691984967004334886478290263404148889262351481071543549907330916277372849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bd8504cace00ba52
  have hBridge3 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65185816537 : Int) * (-65185816537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4249190677595422672369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P07AtanDown ^ 2) = (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanDown) := pow_two q11EdgeS002G012082P07AtanDown
  have hBridge10 : (q11EdgeS002G012082P07AtanDown ^ 2) = N3.frac (4249190677595422672369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1385259381304171604040538190950484035691984967004334886478290263404148889262351481071543549907330916277372849 : Int) * (4249190677595422672369 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5886231249089288923837547823974825100964459782104766085417299716671103575111660575192897190266298323565268152497615515998183109281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P07AtanP5 * (q11EdgeS002G012082P07AtanDown ^ 2)) = N3.frac (5886231249089288923837547823974825100964459782104766085417299716671103575111660575192897190266298323565268152497615515998183109281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5886231249089288923837547823974825100964459782104766085417299716671103575111660575192897190266298323565268152497615515998183109281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5886231249089288923837547823974825100964459782104766085417299716671103575111660575192897190266298323565268152497615515998183109281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P07AtanP5 * (q11EdgeS002G012082P07AtanDown ^ 2)) = q11EdgeS002G012082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P07AtanDown ^ 2) 5 q11EdgeS002G012082P07AtanP5 q11EdgeS002G012082P07AtanP6 q11EdgeS002G012082P07AtanP5_exact hBridge19
def q11EdgeS002G012082P07AtanSeries : QI := ⟨((-2227484345520903066874823099783643903300916600592674259357768890953540929052724349446072142201806150686347850645500160999733242280908105944281125366330693313 : Rat) / (45045 * 2 ^ 507)), ((-2227484345501078609032355450156325924429712761180764095578853159777680472687064961150230665866599635560950909784986309711845657593628155147499065319773825343 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G012082P07AtanShifted : QI := ⟨((228513830746373834738985571631555213262757462917248503331612476706122738039958214362338401730669528609783930895854037930600446522204842749570732867514213405544680330252047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((228513830748264442370689407966745461443919184782394335389058478070129446075129890270700733610392404953370324976547460400135909617205166265160091104281112161352778072568049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G012082P07AtanPositive : QI := ⟨((2598802206661464186776401488989479936130474469262030293259352450478774015129057323182498234614691500257405654759518591163612773910594161787464881061077157387412470918172431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2598802206663354794417104951785405151995641570149002248596314970456306715195617845506625358172823102511924476898611693366965478868785766028067068357970362755164366483075313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G012082P07AtanValue : QI := ⟨((793758845709 : Rat) / 549755813888), ((396879422855 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_81137695def3da45 : q11EdgeS002G012082P07AtanSeries.lo = N3.frac (-2227484345520903066874823099783643903300916600592674259357768890953540929052724349446072142201806150686347850645500160999733242280908105944281125366330693313) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d71ab08fd1d8e088 : q11EdgeS002G012082P07AtanSeries.hi = N3.frac (-2227484345501078609032355450156325924429712761180764095578853159777680472687064961150230665866599635560950909784986309711845657593628155147499065319773825343) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanSeries_exact : atser q11EdgeS002G012082P07AtanRatio = q11EdgeS002G012082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082P07AtanRatio q11EdgeS002G012082P07AtanDown q11EdgeS002G012082P07AtanUp q11EdgeS002G012082P07AtanH0 q11EdgeS002G012082P07AtanP6 q11EdgeS002G012082P07AtanSeries
    q11EdgeS002G012082P07AtanDown_exact q11EdgeS002G012082P07AtanUp_exact q11EdgeS002G012082P07AtanH0_exact q11EdgeS002G012082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P07AtanDown = N3.frac (-65185816537) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G012082P07AtanUp = N3.frac (-130371633073) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082P07AtanH0 = N3.frac (8697181561472512674285372573458970379483955645049507619843806779624014931941922432614850671720989504503345656382030399797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dfbb9634326ab641
  have hBridge7 : q11EdgeS002G012082P07AtanP6 = N3.frac (5886231249089288923837547823974825100964459782104766085417299716671103575111660575192897190266298323565268152497615515998183109281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_de744083e09da361
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-65185816537 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65185816536 rfl
  have hBridge11 : q11EdgeS002G012082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-65185816537 : Int) * (8697181561472512674285372573458970379483955645049507619843806779624014931941922432614850671720989504503345656382030399797 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-566932881655126398754373534156187998653958401413242695989321929332247827192914696831516401068455635892657625259614876824724004042989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanH0) = N3.frac (-566932881655126398754373534156187998653958401413242695989321929332247827192914696831516401068455635892657625259614876824724004042989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G012082P07AtanDown) = N3.frac (65185816537) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-65185816537) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (65185816537 : Int) * (5886231249089288923837547823974825100964459782104766085417299716671103575111660575192897190266298323565268152497615515998183109281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (383698790297490736121060558445586519138131777113596277757311770416864638016553505543940089630201704694036233533918503355822152586923487979897 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G012082P07AtanDown) * q11EdgeS002G012082P07AtanP6) = N3.frac (383698790297490736121060558445586519138131777113596277757311770416864638016553505543940089630201704694036233533918503355822152586923487979897) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (383698790297490736121060558445586519138131777113596277757311770416864638016553505543940089630201704694036233533918503355822152586923487979897 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (383698790297490736121060558445586519138131777113596277757311770416864638016553505543940089630201704694036233533918503355822152586923487979897 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G012082P07AtanDown) * q11EdgeS002G012082P07AtanP6) / (13 : Rat)) = N3.frac (383698790297490736121060558445586519138131777113596277757311770416864638016553505543940089630201704694036233533918503355822152586923487979897) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-566932881655126398754373534156187998653958401413242695989321929332247827192914696831516401068455635892657625259614876824724004042989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (383698790297490736121060558445586519138131777113596277757311770416864638016553505543940089630201704694036233533918503355822152586923487979897 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2227484345520903066874823099783643903300916600592674259357768890953540929052724349446072142201806150686347850645500160999733242280908105944281125366330693313 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanH0) - (((-q11EdgeS002G012082P07AtanDown) * q11EdgeS002G012082P07AtanP6) / (13 : Rat))) = N3.frac (-2227484345520903066874823099783643903300916600592674259357768890953540929052724349446072142201806150686347850645500160999733242280908105944281125366330693313) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-566932881655126398754373534156187998653958401413242695989321929332247827192914696831516401068455635892657625259614876824724004042989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (383698790297490736121060558445586519138131777113596277757311770416864638016553505543940089630201704694036233533918503355822152586923487979897 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2227484345518244034258061488982324953630888686015047006142371668748682758483735477504617426408386645865210552831970489901343187052652258426853745594630007103 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanH0) + (((-q11EdgeS002G012082P07AtanDown) * q11EdgeS002G012082P07AtanP6) / (13 : Rat))) = N3.frac (-2227484345518244034258061488982324953630888686015047006142371668748682758483735477504617426408386645865210552831970489901343187052652258426853745594630007103) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-130371633073 : Int) * 549755813888 - (-65185816537 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G012082P07AtanUp - q11EdgeS002G012082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2227484345518244034258061488982324953630888686015047006142371668748682758483735477504617426408386645865210552831970489901343187052652258426853745594630007103 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2227484345501078609032355450156325924429712761180764095578853159777680472687064961150230665866599635560950909784986309711845657593628155147499065319773825343 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanH0) + (((-q11EdgeS002G012082P07AtanDown) * q11EdgeS002G012082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P07AtanUp - q11EdgeS002G012082P07AtanDown)) = N3.frac (-2227484345501078609032355450156325924429712761180764095578853159777680472687064961150230665866599635560950909784986309711845657593628155147499065319773825343) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G012082P07AtanSeries.lo = N3.frac (-2227484345520903066874823099783643903300916600592674259357768890953540929052724349446072142201806150686347850645500160999733242280908105944281125366330693313) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81137695def3da45
  have hBridge53 : q11EdgeS002G012082P07AtanSeries.hi = N3.frac (-2227484345501078609032355450156325924429712761180764095578853159777680472687064961150230665866599635560950909784986309711845657593628155147499065319773825343) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d71ab08fd1d8e088
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2227484345520903066874823099783643903300916600592674259357768890953540929052724349446072142201806150686347850645500160999733242280908105944281125366330693313 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2227484345520903066874823099783643903300916600592674259357768890953540929052724349446072142201806150686347850645500160999733242280908105944281125366330693313 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanH0) - (((-q11EdgeS002G012082P07AtanDown) * q11EdgeS002G012082P07AtanP6) / (13 : Rat))) = q11EdgeS002G012082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2227484345501078609032355450156325924429712761180764095578853159777680472687064961150230665866599635560950909784986309711845657593628155147499065319773825343 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2227484345501078609032355450156325924429712761180764095578853159777680472687064961150230665866599635560950909784986309711845657593628155147499065319773825343 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G012082P07AtanDown * q11EdgeS002G012082P07AtanH0) + (((-q11EdgeS002G012082P07AtanDown) * q11EdgeS002G012082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P07AtanUp - q11EdgeS002G012082P07AtanDown)) = q11EdgeS002G012082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cdbdc3851cb5179d : q11EdgeS002G012082P07AtanShifted.lo = N3.frac (228513830746373834738985571631555213262757462917248503331612476706122738039958214362338401730669528609783930895854037930600446522204842749570732867514213405544680330252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67a8b3398a822bcb : q11EdgeS002G012082P07AtanShifted.hi = N3.frac (228513830748264442370689407966745461443919184782394335389058478070129446075129890270700733610392404953370324976547460400135909617205166265160091104281112161352778072568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanShifted_exact : atanS q11EdgeS002G012082P07AtanReduced = q11EdgeS002G012082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082P07AtanReduced q11EdgeS002G012082P07AtanRatio q11EdgeS002G012082P07AtanIndex q11EdgeS002G012082P07AtanSeries q11EdgeS002G012082P07AtanShifted
    q11EdgeS002G012082P07AtanIndex_exact q11EdgeS002G012082P07AtanRatio_exact q11EdgeS002G012082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G012082P07AtanSeries.lo = N3.frac (-2227484345520903066874823099783643903300916600592674259357768890953540929052724349446072142201806150686347850645500160999733242280908105944281125366330693313) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81137695def3da45
  have hBridge9 : q11EdgeS002G012082P07AtanSeries.hi = N3.frac (-2227484345501078609032355450156325924429712761180764095578853159777680472687064961150230665866599635560950909784986309711845657593628155147499065319773825343) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d71ab08fd1d8e088
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2227484345520903066874823099783643903300916600592674259357768890953540929052724349446072142201806150686347850645500160999733242280908105944281125366330693313 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (228513830746373834738985571631555213262757462917248503331612476706122738039958214362338401730669528609783930895854037930600446522204842749570732867514213405544680330252047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G012082P07AtanSeries.lo) = N3.frac (228513830746373834738985571631555213262757462917248503331612476706122738039958214362338401730669528609783930895854037930600446522204842749570732867514213405544680330252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2227484345501078609032355450156325924429712761180764095578853159777680472687064961150230665866599635560950909784986309711845657593628155147499065319773825343 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (228513830748264442370689407966745461443919184782394335389058478070129446075129890270700733610392404953370324976547460400135909617205166265160091104281112161352778072568049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G012082P07AtanSeries.hi) = N3.frac (228513830748264442370689407966745461443919184782394335389058478070129446075129890270700733610392404953370324976547460400135909617205166265160091104281112161352778072568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G012082P07AtanShifted.lo = N3.frac (228513830746373834738985571631555213262757462917248503331612476706122738039958214362338401730669528609783930895854037930600446522204842749570732867514213405544680330252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cdbdc3851cb5179d
  have hBridge21 : q11EdgeS002G012082P07AtanShifted.hi = N3.frac (228513830748264442370689407966745461443919184782394335389058478070129446075129890270700733610392404953370324976547460400135909617205166265160091104281112161352778072568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67a8b3398a822bcb
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (228513830746373834738985571631555213262757462917248503331612476706122738039958214362338401730669528609783930895854037930600446522204842749570732867514213405544680330252047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (228513830746373834738985571631555213262757462917248503331612476706122738039958214362338401730669528609783930895854037930600446522204842749570732867514213405544680330252047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G012082P07AtanSeries.lo) = q11EdgeS002G012082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (228513830748264442370689407966745461443919184782394335389058478070129446075129890270700733610392404953370324976547460400135909617205166265160091104281112161352778072568049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (228513830748264442370689407966745461443919184782394335389058478070129446075129890270700733610392404953370324976547460400135909617205166265160091104281112161352778072568049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G012082P07AtanSeries.hi) = q11EdgeS002G012082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G012082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4429ac28c215e04b : q11EdgeS002G012082P07AtanPositive.lo = N3.frac (2598802206661464186776401488989479936130474469262030293259352450478774015129057323182498234614691500257405654759518591163612773910594161787464881061077157387412470918172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90254d0f9c686cae : q11EdgeS002G012082P07AtanPositive.hi = N3.frac (2598802206663354794417104951785405151995641570149002248596314970456306715195617845506625358172823102511924476898611693366965478868785766028067068357970362755164366483075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P07AtanPositive_exact : atanP q11EdgeS002G012082P07AtanMagnitude = q11EdgeS002G012082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082P07AtanMagnitude q11EdgeS002G012082P07AtanReduced q11EdgeS002G012082P07AtanShifted q11EdgeS002G012082P07AtanPositive
    q11EdgeS002G012082P07AtanReduced_exact q11EdgeS002G012082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P07AtanMagnitude = N3.frac (199212465739521724547) (25428262334375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25428262334375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25428262334374999999 rfl
  have hInt7 : (1 : Int) * 25428262334375000000 < (199212465739521724547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173784203405146724546 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082P07AtanShifted.lo = N3.frac (228513830746373834738985571631555213262757462917248503331612476706122738039958214362338401730669528609783930895854037930600446522204842749570732867514213405544680330252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cdbdc3851cb5179d
  have hBridge24 : q11EdgeS002G012082P07AtanShifted.hi = N3.frac (228513830748264442370689407966745461443919184782394335389058478070129446075129890270700733610392404953370324976547460400135909617205166265160091104281112161352778072568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67a8b3398a822bcb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (228513830748264442370689407966745461443919184782394335389058478070129446075129890270700733610392404953370324976547460400135909617205166265160091104281112161352778072568049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2598802206661464186776401488989479936130474469262030293259352450478774015129057323182498234614691500257405654759518591163612773910594161787464881061077157387412470918172431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P07AtanShifted.hi) = N3.frac (2598802206661464186776401488989479936130474469262030293259352450478774015129057323182498234614691500257405654759518591163612773910594161787464881061077157387412470918172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (228513830746373834738985571631555213262757462917248503331612476706122738039958214362338401730669528609783930895854037930600446522204842749570732867514213405544680330252047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2598802206663354794417104951785405151995641570149002248596314970456306715195617845506625358172823102511924476898611693366965478868785766028067068357970362755164366483075313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P07AtanShifted.lo) = N3.frac (2598802206663354794417104951785405151995641570149002248596314970456306715195617845506625358172823102511924476898611693366965478868785766028067068357970362755164366483075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082P07AtanPositive.lo = N3.frac (2598802206661464186776401488989479936130474469262030293259352450478774015129057323182498234614691500257405654759518591163612773910594161787464881061077157387412470918172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4429ac28c215e04b
  have hBridge46 : q11EdgeS002G012082P07AtanPositive.hi = N3.frac (2598802206663354794417104951785405151995641570149002248596314970456306715195617845506625358172823102511924476898611693366965478868785766028067068357970362755164366483075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90254d0f9c686cae
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2598802206661464186776401488989479936130474469262030293259352450478774015129057323182498234614691500257405654759518591163612773910594161787464881061077157387412470918172431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2598802206661464186776401488989479936130474469262030293259352450478774015129057323182498234614691500257405654759518591163612773910594161787464881061077157387412470918172431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P07AtanShifted.hi) = q11EdgeS002G012082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2598802206663354794417104951785405151995641570149002248596314970456306715195617845506625358172823102511924476898611693366965478868785766028067068357970362755164366483075313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2598802206663354794417104951785405151995641570149002248596314970456306715195617845506625358172823102511924476898611693366965478868785766028067068357970362755164366483075313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P07AtanShifted.lo) = q11EdgeS002G012082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082P07AtanValue_exact : atanI q11EdgeS002G012082P07AtanArgument = q11EdgeS002G012082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082P07AtanArgument q11EdgeS002G012082P07AtanMagnitude q11EdgeS002G012082P07AtanPositive q11EdgeS002G012082P07AtanValue
    q11EdgeS002G012082P07AtanMagnitude_exact q11EdgeS002G012082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P07AtanArgument = N3.frac (199212465739521724547) (25428262334375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25428262334375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25428262334374999999 rfl
  have hInt7 : (0 : Int) * 25428262334375000000 ≤ (199212465739521724547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199212465739521724547 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P07AtanPositive.lo = N3.frac (2598802206661464186776401488989479936130474469262030293259352450478774015129057323182498234614691500257405654759518591163612773910594161787464881061077157387412470918172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4429ac28c215e04b
  have hBridge10 : q11EdgeS002G012082P07AtanPositive.hi = N3.frac (2598802206663354794417104951785405151995641570149002248596314970456306715195617845506625358172823102511924476898611693366965478868785766028067068357970362755164366483075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90254d0f9c686cae
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1587517691418 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2598802206661464186776401488989479936130474469262030293259352450478774015129057323182498234614691500257405654759518591163612773910594161787464881061077157387412470918172431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142854322238609657834373253964347109262801490476122515794070672777461338768478842640268696069904987871974656612595390428654301488388152607404527885661351962030907857043456 rfl
  have hInt13 : (2598802206661464186776401488989479936130474469262030293259352450478774015129057323182498234614691500257405654759518591163612773910594161787464881061077157387412470918172431 : Int) * 1099511627776 < ((1587517691418 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1657070969908383878966702550400877546640502232229075890483698610375496996913266339546216915610030958891473716025660754573911510536873169781355036631714648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS002G012082P07AtanPositive.lo) = N3.frac (1587517691418) 1099511627776 := root129_rdn_cert (1587517691418 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1587517691420 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2598802206663354794417104951785405151995641570149002248596314970456306715195617845506625358172823102511924476898611693366965478868785766028067068357970362755164366483075313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 421674114607223453500887645473181687836845771976155029516199388076846449308533962207738040482950622893009371996204038660005293344422135491722584899432742237953751030693887 rfl
  have hInt17 : (2598802206663354794417104951785405151995641570149002248596314970456306715195617845506625358172823102511924476898611693366965478868785766028067068357970362755164366483075313 : Int) * 1099511627776 ≤ (1587517691420 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1378251177539770083300188158892042968066457950729043376761569895076111886373211219978747571196985323870439000642052106342560518680839186897036979617943257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS002G012082P07AtanPositive.hi) = N3.frac (1587517691420) 1099511627776 := root129_rup_cert (1587517691420 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082P07AtanValue.lo = N3.frac (793758845709) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G012082P07AtanValue.hi = N3.frac (396879422855) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1587517691418 : Int) * 549755813888 = (793758845709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082P07AtanPositive.lo) = q11EdgeS002G012082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1587517691420 : Int) * 274877906944 = (396879422855 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082P07AtanPositive.hi) = q11EdgeS002G012082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082P07 : EV := ⟨⟨((-198668469931 : Rat) / 274877906944), ((-794673879721 : Rat) / 1099511627776)⟩, ⟨((270433480035 : Rat) / 1099511627776), ((67608370009 : Rat) / 274877906944)⟩, ⟨((793758845709 : Rat) / 549755813888), ((396879422855 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G012082P07AtU_exact : edge q11EdgeS002G012082P07U q11EdgeS002G012082Y = q11EdgeS002G012082P07 := by
  refine q11Edge082_exact q11EdgeS002G012082P07U q11EdgeS002G012082Y q11EdgeS002G012082P07LogArgument q11EdgeS002G012082P07AtanArgument q11EdgeS002G012082P07LogValue q11EdgeS002G012082P07AtanValue q11EdgeS002G012082P07
    q11EdgeS002G012082P07LogArgument_exact q11EdgeS002G012082P07AtanArgument_exact q11EdgeS002G012082P07LogValue_exact q11EdgeS002G012082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P07U = N3.frac (199212465739521724547) (157039118773900780625) := rfl
  have hBridge5 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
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
  have hInt17 : 0 < (157039118773900780625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157039118773900780624 rfl
  have hInt18 : (0 : Int) * 157039118773900780625 ≤ (199212465739521724547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199212465739521724547 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082P07LogValue.lo = N3.frac (270433480035) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G012082P07LogValue.hi = N3.frac (67608370009) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (270433480035 : Int) * (1099511627776 : Int) = (270433480035 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.lo) = N3.frac (270433480035) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (67608370009 : Int) * (274877906944 : Int) = (67608370009 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.hi) = N3.frac (67608370009) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082P07AtanValue.lo = N3.frac (793758845709) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G012082P07AtanValue.hi = N3.frac (396879422855) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((270433480035 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-829078147741 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.lo) - (1 : Rat)) = N3.frac (-829078147741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157039118773900780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172666337107600248610110832640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199212465739521724547 : Int) * (-829078147741 : Int) * (172666337107600248610110832640000 : Int) = (-165162702102240093166656772298327 : Int) * 157039118773900780625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.lo) - (1 : Rat))) = N3.frac (-165162702102240093166656772298327) (172666337107600248610110832640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2158329213845003107626385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (793758845709 : Int) * (2158329213845003107626385408 : Int) = (504597703972978544798671875 : Int) * 251262590038241249 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082P07AtanValue.lo) = N3.frac (504597703972978544798671875) (2158329213845003107626385408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172666337107600248610110832640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2158329213845003107626385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172666337107600248610110832640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-165162702102240093166656772298327 : Int) * 2158329213845003107626385408 + (504597703972978544798671875 : Int) * 172666337107600248610110832640000) * (172666337107600248610110832640000 : Int) = (-124794885784401809582763022298327 : Int) * 172666337107600248610110832640000 * 2158329213845003107626385408 := rfl
  have hBridge57 : ((q11EdgeS002G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P07AtanValue.lo)) = N3.frac (-124794885784401809582763022298327) (172666337107600248610110832640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((67608370009 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-207269536935 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.hi) - (1 : Rat)) = N3.frac (-207269536935) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157039118773900780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8633316855380012430505541632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199212465739521724547 : Int) * (-207269536935 : Int) * (8633316855380012430505541632000 : Int) = (-8258135105102044035045862528689 : Int) * 157039118773900780625 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.hi) - (1 : Rat))) = N3.frac (-8258135105102044035045862528689) (8633316855380012430505541632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079164606922501553813192704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (396879422855 : Int) * (1079164606922501553813192704 : Int) = (252298851986807125678515625 : Int) * 251262590038241249 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082P07AtanValue.hi) = N3.frac (252298851986807125678515625) (1079164606922501553813192704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8633316855380012430505541632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079164606922501553813192704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8633316855380012430505541632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8258135105102044035045862528689 : Int) * 1079164606922501553813192704 + (252298851986807125678515625 : Int) * 8633316855380012430505541632000) * (8633316855380012430505541632000 : Int) = (-6239744289207587029617737528689 : Int) * 8633316855380012430505541632000 * 1079164606922501553813192704 := rfl
  have hBridge77 : ((q11EdgeS002G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P07AtanValue.hi)) = N3.frac (-6239744289207587029617737528689) (8633316855380012430505541632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172666337107600248610110832640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-794673879724 : Int) * 172666337107600248610110832640000 ≤ (-124794885784401809582763022298327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101121765479947948773948939829248 rfl
  have hInt80 : (-124794885784401809582763022298327 : Int) * 1099511627776 < ((-794673879724 : Int)+1) * 172666337107600248610110832640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71544571627652299836161892810751 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P07AtanValue.lo))) = N3.frac (-794673879724) 1099511627776 := root129_rdn_cert (-794673879724 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8633316855380012430505541632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-794673879721 : Int)-1) * 8633316855380012430505541632000 < (-6239744289207587029617737528689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1537142698242361311265697038335 rfl
  have hInt84 : (-6239744289207587029617737528689 : Int) * 1099511627776 ≤ (-794673879721 : Int) * 8633316855380012430505541632000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7096174157137651119239844593664 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P07AtanValue.hi))) = N3.frac (-794673879721) 1099511627776 := root129_rup_cert (-794673879721 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082P07.g.lo = N3.frac (-198668469931) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-794673879724 : Int) * 274877906944 = (-198668469931 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P07AtanValue.lo))) = q11EdgeS002G012082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082P07.g.hi = N3.frac (-794673879721) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-794673879721 : Int) * 1099511627776 = (-794673879721 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P07AtanValue.hi))) = q11EdgeS002G012082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082P07.l.lo = N3.frac (270433480035) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (270433480035 : Int) * 1099511627776 = (270433480035 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.lo) = q11EdgeS002G012082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082P07.l.hi = N3.frac (67608370009) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (67608370009 : Int) * 274877906944 = (67608370009 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P07LogValue.hi) = q11EdgeS002G012082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082P07.a.lo = N3.frac (793758845709) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (793758845709 : Int) * 549755813888 = (793758845709 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G012082P07AtanValue.lo = q11EdgeS002G012082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082P07.a.hi = N3.frac (396879422855) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (396879422855 : Int) * 274877906944 = (396879422855 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G012082P07AtanValue.hi = q11EdgeS002G012082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082P07_exact : edge (q11EdgeS002G012082X - pinnedEdge 7) q11EdgeS002G012082Y = q11EdgeS002G012082P07 := by
  rw [q11EdgeS002G012082P07U_exact]
  exact q11EdgeS002G012082P07AtU_exact

end Li2Lean.P0.Q11Data
end
