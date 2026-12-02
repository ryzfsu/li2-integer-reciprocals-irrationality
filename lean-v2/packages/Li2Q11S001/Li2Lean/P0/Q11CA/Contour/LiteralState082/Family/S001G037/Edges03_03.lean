/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G037.Coordinates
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
def q11EdgeS001G037082P03U : Rat := ((34739345774436013959 : Rat) / 19600423085092861250)
def q11EdgeS001G037082P03LogArgument : Rat := ((1213907117014252558778646082954442853681 : Rat) / 384176585114641156801412535711751562500)
def q11EdgeS001G037082P03AtanArgument : Rat := ((11579781924812004653 : Rat) / 887253701562500000)
theorem q11EdgeS001G037082P03U_exact : q11EdgeS001G037082X - pinnedEdge 3 = q11EdgeS001G037082P03U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19600423085092861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 32 - (20 : Int) * 78401692340371445000) * (19600423085092861250 : Int) = (34739345774436013959 : Int) * 78401692340371445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G037082X - pinnedEdge 3) = N3.frac (34739345774436013959) (19600423085092861250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082P03U = N3.frac (34739345774436013959) (19600423085092861250) := rfl
  have hInt9 : (19600423085092861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19600423085092861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34739345774436013959 : Int) * 19600423085092861250 = (34739345774436013959 : Int) * 19600423085092861250 := rfl
  have hBridge12 : (q11EdgeS001G037082X - pinnedEdge 3) = q11EdgeS001G037082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082P03LogArgument_exact : q11EdgeS001G037082P03U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082P03LogArgument := by
  have hBridge1 : q11EdgeS001G037082P03U = N3.frac (34739345774436013959) (19600423085092861250) := rfl
  have hInt2 : (19600423085092861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19600423085092861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384176585114641156801412535711751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34739345774436013959 : Int) * (34739345774436013959 : Int) * (384176585114641156801412535711751562500 : Int) = (1206822144835825338444173426704442853681 : Int) * 19600423085092861250 * 19600423085092861250 := rfl
  have hBridge6 : (q11EdgeS001G037082P03U * q11EdgeS001G037082P03U) = N3.frac (1206822144835825338444173426704442853681) (384176585114641156801412535711751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03U ^ 2) = (q11EdgeS001G037082P03U * q11EdgeS001G037082P03U) := pow_two q11EdgeS001G037082P03U
  have hBridge8 : (q11EdgeS001G037082P03U ^ 2) = N3.frac (1206822144835825338444173426704442853681) (384176585114641156801412535711751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt10 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129408883750000 : Int) * (2129408883750000 : Int) * (245873014473370340352904022855521 : Int) = (4534382194193421014062500000000 : Int) * 15680338468074289 * 15680338468074289 := rfl
  have hBridge14 : (q11EdgeS001G037082Y * q11EdgeS001G037082Y) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G037082Y ^ 2) = (q11EdgeS001G037082Y * q11EdgeS001G037082Y) := pow_two q11EdgeS001G037082Y
  have hBridge16 : (q11EdgeS001G037082Y ^ 2) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := hBridge15.trans hBridge14
  have hInt17 : (384176585114641156801412535711751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (384176585114641156801412535711751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1206822144835825338444173426704442853681 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 384176585114641156801412535711751562500) * (384176585114641156801412535711751562500 : Int) = (1213907117014252558778646082954442853681 : Int) * 384176585114641156801412535711751562500 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082P03U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (1213907117014252558778646082954442853681) (384176585114641156801412535711751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082P03LogArgument = N3.frac (1213907117014252558778646082954442853681) (384176585114641156801412535711751562500) := rfl
  have hInt23 : (384176585114641156801412535711751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384176585114641156801412535711751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1213907117014252558778646082954442853681 : Int) * 384176585114641156801412535711751562500 = (1213907117014252558778646082954442853681 : Int) * 384176585114641156801412535711751562500 := rfl
  have hBridge26 : ((q11EdgeS001G037082P03U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082P03AtanArgument_exact : q11EdgeS001G037082P03U / q11EdgeS001G037082Y = q11EdgeS001G037082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G037082P03U = N3.frac (34739345774436013959) (19600423085092861250) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (19600423085092861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (887253701562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34739345774436013959 : Int) * 15680338468074289 * (887253701562500000 : Int) = (11579781924812004653 : Int) * 19600423085092861250 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082P03U / q11EdgeS001G037082Y) = N3.frac (11579781924812004653) (887253701562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082P03AtanArgument = N3.frac (11579781924812004653) (887253701562500000) := rfl
  have hInt10 : (887253701562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (887253701562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11579781924812004653 : Int) * 887253701562500000 = (11579781924812004653 : Int) * 887253701562500000 := rfl
  have hBridge13 : (q11EdgeS001G037082P03U / q11EdgeS001G037082Y) = q11EdgeS001G037082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082P03LogK : Int := 2
def q11EdgeS001G037082P03LogDown : Rat := ((434274576429 : Rat) / 549755813888)
def q11EdgeS001G037082P03LogUp : Rat := ((868549152859 : Rat) / 1099511627776)
def q11EdgeS001G037082P03LogY : Rat := ((-115481237459 : Rat) / 984030390317)
theorem q11EdgeS001G037082P03LogK_exact : logRed q11EdgeS001G037082P03LogArgument = q11EdgeS001G037082P03LogK := by
  have hBridge1 : q11EdgeS001G037082P03LogArgument = N3.frac (1213907117014252558778646082954442853681) (384176585114641156801412535711751562500) := rfl
  have hInt2 : (384176585114641156801412535711751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (84850901383346335650789923493724679221 : Int) * 1213907117014252558778646082954442853681 + (-268108773582810375154983965149868803721 : Int) * 384176585114641156801412535711751562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082P03LogArgument.num = (1213907117014252558778646082954442853681 : Int) ∧ q11EdgeS001G037082P03LogArgument.den = (384176585114641156801412535711751562500 : Nat) := N3.canonical hInt2 (84850901383346335650789923493724679221) (-268108773582810375154983965149868803721) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1213907117014252558778646082954442853681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1213907117014252558778646082954442853681 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1213907117014252558778646082954442853681 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 384176585114641156801412535711751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (384176585114641156801412535711751562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 384176585114641156801412535711751562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (384176585114641156801412535711751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (768353170229282313602825071423503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1213907117014252558778646082954442853681 : Int) * 1 * (768353170229282313602825071423503125000 : Int) = (1213907117014252558778646082954442853681 : Int) * 384176585114641156801412535711751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082P03LogArgument / pow2z (1 : Int)) = N3.frac (1213907117014252558778646082954442853681) (768353170229282313602825071423503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (768353170229282313602825071423503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768353170229282313602825071423503124999 rfl
  have hInt41 : (4 : Int) * 768353170229282313602825071423503125000 < (1213907117014252558778646082954442853681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568308670125628421924637963169316061042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G037082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G037082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1213907117014252558778646082954442853681 : Int) - (Nat.log2 384176585114641156801412535711751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G037082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G037082P03LogDown_exact : rdn (q11EdgeS001G037082P03LogArgument / pow2z q11EdgeS001G037082P03LogK) = q11EdgeS001G037082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G037082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P03LogArgument = N3.frac (1213907117014252558778646082954442853681) (384176585114641156801412535711751562500) := rfl
  have hInt10 : (384176585114641156801412535711751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1213907117014252558778646082954442853681 : Int) * 1 * (1536706340458564627205650142847006250000 : Int) = (1213907117014252558778646082954442853681 : Int) * 384176585114641156801412535711751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P03LogArgument / pow2z q11EdgeS001G037082P03LogK) = N3.frac (1213907117014252558778646082954442853681) (1536706340458564627205650142847006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1536706340458564627205650142847006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (868549152858 : Int) * 1536706340458564627205650142847006250000 ≤ (1213907117014252558778646082954442853681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408497684570261817751822563035540943456 rfl
  have hInt18 : (1213907117014252558778646082954442853681 : Int) * 1099511627776 < ((868549152858 : Int)+1) * 1536706340458564627205650142847006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128208655888302809453827579811465306543 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082P03LogArgument / pow2z q11EdgeS001G037082P03LogK)) = N3.frac (868549152858) 1099511627776 := root129_rdn_cert (868549152858 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P03LogDown = N3.frac (434274576429) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868549152858 : Int) * 549755813888 = (434274576429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082P03LogArgument / pow2z q11EdgeS001G037082P03LogK)) = q11EdgeS001G037082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P03LogUp_exact : rup (q11EdgeS001G037082P03LogArgument / pow2z q11EdgeS001G037082P03LogK) = q11EdgeS001G037082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G037082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P03LogArgument = N3.frac (1213907117014252558778646082954442853681) (384176585114641156801412535711751562500) := rfl
  have hInt10 : (384176585114641156801412535711751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1213907117014252558778646082954442853681 : Int) * 1 * (1536706340458564627205650142847006250000 : Int) = (1213907117014252558778646082954442853681 : Int) * 384176585114641156801412535711751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P03LogArgument / pow2z q11EdgeS001G037082P03LogK) = N3.frac (1213907117014252558778646082954442853681) (1536706340458564627205650142847006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1536706340458564627205650142847006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((868549152859 : Int)-1) * 1536706340458564627205650142847006250000 < (1213907117014252558778646082954442853681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408497684570261817751822563035540943455 rfl
  have hInt18 : (1213907117014252558778646082954442853681 : Int) * 1099511627776 ≤ (868549152859 : Int) * 1536706340458564627205650142847006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1128208655888302809453827579811465306544 rfl
  have hBridge19 : (rup (q11EdgeS001G037082P03LogArgument / pow2z q11EdgeS001G037082P03LogK)) = N3.frac (868549152859) 1099511627776 := root129_rup_cert (868549152859 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P03LogUp = N3.frac (868549152859) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868549152859 : Int) * 1099511627776 = (868549152859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082P03LogArgument / pow2z q11EdgeS001G037082P03LogK)) = q11EdgeS001G037082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P03LogY_exact : logCoordinate q11EdgeS001G037082P03LogDown = q11EdgeS001G037082P03LogY := by
  have hBridge1 : q11EdgeS001G037082P03LogDown = N3.frac (434274576429) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((434274576429 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-115481237459 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082P03LogDown - (1 : Rat)) = N3.frac (-115481237459) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((434274576429 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (984030390317 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082P03LogDown + (1 : Rat)) = N3.frac (984030390317) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115481237459 : Int) * 549755813888 * (984030390317 : Int) = (-115481237459 : Int) * 549755813888 * (984030390317 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082P03LogDown - (1 : Rat)) / (q11EdgeS001G037082P03LogDown + (1 : Rat))) = N3.frac (-115481237459) (984030390317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082P03LogDown = ((q11EdgeS001G037082P03LogDown - (1 : Rat)) / (q11EdgeS001G037082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082P03LogDown = N3.frac (-115481237459) (984030390317) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt23 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115481237459 : Int) * 984030390317 = (-115481237459 : Int) * 984030390317 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082P03LogDown = q11EdgeS001G037082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082P03LogH0 : Rat := ((423346576877289039829593842557433876764693011691021705174613034515624266756758908139292747129252877466616643580463755809236 : Rat) / 421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255)
def q11EdgeS001G037082P03LogH1 : Rat := ((146272072373095011419053735558947435502452546614250709118509165869229282528987460763956899976931301 : Rat) / 435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295)
def q11EdgeS001G037082P03LogH2 : Rat := ((90778607048919524418923091099596757771677566579132332140620736985429559456 : Rat) / 449424005426448271093660183759574305742979517452186976896262728720362033655)
def q11EdgeS001G037082P03LogH3 : Rat := ((93831449586257048026885145239105645708311172955615 : Rat) / 649781405720305171619485861288785257773070675150853)
def q11EdgeS001G037082P03LogH4 : Rat := ((10771497145587258543955508 : Rat) / 95863265097675309368688411)
def q11EdgeS001G037082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P03LogP1 : Rat := ((13335916205061944776681 : Rat) / 968315809067427367360489)
def q11EdgeS001G037082P03LogP2 : Rat := ((177846661028433782727314345186568058961375761 : Rat) / 937635506089906452553370651210368337334878319121)
def q11EdgeS001G037082P03LogP3 : Rat := ((2371748168825248720543508308564756288069876185907277067319671429241 : Rat) / 907927283689794487057899361130453142915110136267044397770227734788610169)
def q11EdgeS001G037082P03LogP4 : Rat := ((31629434838962627636113139577849222273065021867876127854352628445798472400327629838329121 : Rat) / 879160342280475000273172535317097944935461171661719840105619015652588194835823632171306314212641)
def q11EdgeS001G037082P03LogP5 : Rat := ((421807492625872549559467842476290289720014412834483166366511065702376689510674840555784091928875134534524027401 : Rat) / 851304858135314522161511121938247225249040655817740574110947368408564216396720484613925350795480570997204102650447741449)
def q11EdgeS001G037082P03LogP6 : Rat := ((5625189376325920506867855041021176343392679808986979123965999290368772298821711169096351106199328941557900653723134854966983669836081 : Rat) / 824331952468328558401530895652686750432022958942041555252911352573410930476691232258089174238252931365619573580997381534939789578360090650208561)
theorem q11EdgeS001G037082P03LogH6_exact : hsum (q11EdgeS001G037082P03LogY ^ 2) 6 0 = q11EdgeS001G037082P03LogH6 := by
  have hBridge1 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt2 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge6 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge8 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082P03LogH5_exact : hsum (q11EdgeS001G037082P03LogY ^ 2) 5 1 = q11EdgeS001G037082P03LogH5 := by
  have hBridge1 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt2 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge6 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge8 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13335916205061944776681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 968315809067427367360489 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH6)) = q11EdgeS001G037082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P03LogY ^ 2) 5 0 q11EdgeS001G037082P03LogH6 q11EdgeS001G037082P03LogH5 q11EdgeS001G037082P03LogH6_exact hBridge32
theorem q11EdgeS001G037082P03LogH4_exact : hsum (q11EdgeS001G037082P03LogY ^ 2) 4 2 = q11EdgeS001G037082P03LogH4 := by
  have hBridge1 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt2 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge6 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge8 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P03LogH4 = N3.frac (10771497145587258543955508) (95863265097675309368688411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10651473899741701040965379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13335916205061944776681 : Int) * (1 : Int) * (10651473899741701040965379 : Int) = (13335916205061944776681 : Int) * 968315809067427367360489 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH5) = N3.frac (13335916205061944776681) (10651473899741701040965379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10651473899741701040965379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95863265097675309368688411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10651473899741701040965379 + (13335916205061944776681 : Int) * 9) * (95863265097675309368688411 : Int) = (10771497145587258543955508 : Int) * 9 * 10651473899741701040965379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH5)) = N3.frac (10771497145587258543955508) (95863265097675309368688411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95863265097675309368688411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95863265097675309368688411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10771497145587258543955508 : Int) * 95863265097675309368688411 = (10771497145587258543955508 : Int) * 95863265097675309368688411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH5)) = q11EdgeS001G037082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P03LogY ^ 2) 4 1 q11EdgeS001G037082P03LogH5 q11EdgeS001G037082P03LogH4 q11EdgeS001G037082P03LogH5_exact hBridge32
theorem q11EdgeS001G037082P03LogH3_exact : hsum (q11EdgeS001G037082P03LogY ^ 2) 3 3 = q11EdgeS001G037082P03LogH3 := by
  have hBridge1 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt2 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge6 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge8 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P03LogH3 = N3.frac (93831449586257048026885145239105645708311172955615) (649781405720305171619485861288785257773070675150853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P03LogH4 = N3.frac (10771497145587258543955508) (95863265097675309368688411) := rfl
  have hInt19 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95863265097675309368688411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92825915102900738802783694469826465396152953592979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13335916205061944776681 : Int) * (10771497145587258543955508 : Int) * (92825915102900738802783694469826465396152953592979 : Int) = (143647783336615603443064395611311473165459908948 : Int) * 968315809067427367360489 * 95863265097675309368688411 := rfl
  have hBridge23 : ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH4) = N3.frac (143647783336615603443064395611311473165459908948) (92825915102900738802783694469826465396152953592979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92825915102900738802783694469826465396152953592979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (649781405720305171619485861288785257773070675150853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92825915102900738802783694469826465396152953592979 + (143647783336615603443064395611311473165459908948 : Int) * 7) * (649781405720305171619485861288785257773070675150853 : Int) = (93831449586257048026885145239105645708311172955615 : Int) * 7 * 92825915102900738802783694469826465396152953592979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH4)) = N3.frac (93831449586257048026885145239105645708311172955615) (649781405720305171619485861288785257773070675150853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (649781405720305171619485861288785257773070675150853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649781405720305171619485861288785257773070675150853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93831449586257048026885145239105645708311172955615 : Int) * 649781405720305171619485861288785257773070675150853 = (93831449586257048026885145239105645708311172955615 : Int) * 649781405720305171619485861288785257773070675150853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH4)) = q11EdgeS001G037082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P03LogY ^ 2) 3 2 q11EdgeS001G037082P03LogH4 q11EdgeS001G037082P03LogH3 q11EdgeS001G037082P03LogH4_exact hBridge32
theorem q11EdgeS001G037082P03LogH2_exact : hsum (q11EdgeS001G037082P03LogY ^ 2) 2 4 = q11EdgeS001G037082P03LogH2 := by
  have hBridge1 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt2 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge6 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge8 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P03LogH2 = N3.frac (90778607048919524418923091099596757771677566579132332140620736985429559456) (449424005426448271093660183759574305742979517452186976896262728720362033655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P03LogH3 = N3.frac (93831449586257048026885145239105645708311172955615) (649781405720305171619485861288785257773070675150853) := rfl
  have hInt19 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (649781405720305171619485861288785257773070675150853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89884801085289654218732036751914861148595903490437395379252545744072406731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13335916205061944776681 : Int) * (93831449586257048026885145239105645708311172955615 : Int) * (89884801085289654218732036751914861148595903490437395379252545744072406731 : Int) = (178761192725974040038210869536379324616332617738987352273638248271430545 : Int) * 968315809067427367360489 * 649781405720305171619485861288785257773070675150853 := rfl
  have hBridge23 : ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH3) = N3.frac (178761192725974040038210869536379324616332617738987352273638248271430545) (89884801085289654218732036751914861148595903490437395379252545744072406731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89884801085289654218732036751914861148595903490437395379252545744072406731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (449424005426448271093660183759574305742979517452186976896262728720362033655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89884801085289654218732036751914861148595903490437395379252545744072406731 + (178761192725974040038210869536379324616332617738987352273638248271430545 : Int) * 5) * (449424005426448271093660183759574305742979517452186976896262728720362033655 : Int) = (90778607048919524418923091099596757771677566579132332140620736985429559456 : Int) * 5 * 89884801085289654218732036751914861148595903490437395379252545744072406731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH3)) = N3.frac (90778607048919524418923091099596757771677566579132332140620736985429559456) (449424005426448271093660183759574305742979517452186976896262728720362033655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (449424005426448271093660183759574305742979517452186976896262728720362033655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (449424005426448271093660183759574305742979517452186976896262728720362033655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90778607048919524418923091099596757771677566579132332140620736985429559456 : Int) * 449424005426448271093660183759574305742979517452186976896262728720362033655 = (90778607048919524418923091099596757771677566579132332140620736985429559456 : Int) * 449424005426448271093660183759574305742979517452186976896262728720362033655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH3)) = q11EdgeS001G037082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P03LogY ^ 2) 2 3 q11EdgeS001G037082P03LogH3 q11EdgeS001G037082P03LogH2 q11EdgeS001G037082P03LogH3_exact hBridge32
theorem q11EdgeS001G037082P03LogH1_exact : hsum (q11EdgeS001G037082P03LogY ^ 2) 1 5 = q11EdgeS001G037082P03LogH1 := by
  have hBridge1 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt2 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge6 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge8 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P03LogH1 = N3.frac (146272072373095011419053735558947435502452546614250709118509165869229282528987460763956899976931301) (435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P03LogH2 = N3.frac (90778607048919524418923091099596757771677566579132332140620736985429559456) (449424005426448271093660183759574305742979517452186976896262728720362033655) := rfl
  have hInt19 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (449424005426448271093660183759574305742979517452186976896262728720362033655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13335916205061944776681 : Int) * (90778607048919524418923091099596757771677566579132332140620736985429559456 : Int) * (435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 : Int) = (1210615896816636373980267231626274588101453290066935501082028286552230381076561455691358131845536 : Int) * 968315809067427367360489 * 449424005426448271093660183759574305742979517452186976896262728720362033655 := rfl
  have hBridge23 : ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH2) = N3.frac (1210615896816636373980267231626274588101453290066935501082028286552230381076561455691358131845536) (435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 + (1210615896816636373980267231626274588101453290066935501082028286552230381076561455691358131845536 : Int) * 3) * (435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 : Int) = (146272072373095011419053735558947435502452546614250709118509165869229282528987460763956899976931301 : Int) * 3 * 435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH2)) = N3.frac (146272072373095011419053735558947435502452546614250709118509165869229282528987460763956899976931301) (435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146272072373095011419053735558947435502452546614250709118509165869229282528987460763956899976931301 : Int) * 435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 = (146272072373095011419053735558947435502452546614250709118509165869229282528987460763956899976931301 : Int) * 435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH2)) = q11EdgeS001G037082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P03LogY ^ 2) 1 4 q11EdgeS001G037082P03LogH2 q11EdgeS001G037082P03LogH1 q11EdgeS001G037082P03LogH2_exact hBridge32
theorem q11EdgeS001G037082P03LogH0_exact : hsum (q11EdgeS001G037082P03LogY ^ 2) 0 6 = q11EdgeS001G037082P03LogH0 := by
  have hBridge1 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt2 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge6 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge8 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P03LogH0 = N3.frac (423346576877289039829593842557433876764693011691021705174613034515624266756758908139292747129252877466616643580463755809236) (421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P03LogH1 = N3.frac (146272072373095011419053735558947435502452546614250709118509165869229282528987460763956899976931301) (435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295) := rfl
  have hInt19 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13335916205061944776681 : Int) * (146272072373095011419053735558947435502452546614250709118509165869229282528987460763956899976931301 : Int) * (421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 : Int) = (1950672100308351359645837198001500266417887061240120989694087153384979640382268255399698485489994823000612768492123791981 : Int) * 968315809067427367360489 * 435184369428835125135220404981963482743053279972551320852281412748031156443732697924796625535257295 := rfl
  have hBridge23 : ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH1) = N3.frac (1950672100308351359645837198001500266417887061240120989694087153384979640382268255399698485489994823000612768492123791981) (421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 + (1950672100308351359645837198001500266417887061240120989694087153384979640382268255399698485489994823000612768492123791981 : Int) * 1) * (421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 : Int) = (423346576877289039829593842557433876764693011691021705174613034515624266756758908139292747129252877466616643580463755809236 : Int) * 1 * 421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH1)) = N3.frac (423346576877289039829593842557433876764693011691021705174613034515624266756758908139292747129252877466616643580463755809236) (421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (423346576877289039829593842557433876764693011691021705174613034515624266756758908139292747129252877466616643580463755809236 : Int) * 421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 = (423346576877289039829593842557433876764693011691021705174613034515624266756758908139292747129252877466616643580463755809236 : Int) * 421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P03LogY ^ 2) * q11EdgeS001G037082P03LogH1)) = q11EdgeS001G037082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P03LogY ^ 2) 0 5 q11EdgeS001G037082P03LogH1 q11EdgeS001G037082P03LogH0 q11EdgeS001G037082P03LogH1_exact hBridge32
theorem q11EdgeS001G037082P03LogP0_exact : (q11EdgeS001G037082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P03LogP0 := by
  have hBridge1 : q11EdgeS001G037082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082P03LogP1_exact : (q11EdgeS001G037082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P03LogP1 := by
  have hBridge1 : q11EdgeS001G037082P03LogP1 = N3.frac (13335916205061944776681) (968315809067427367360489) := rfl
  have hBridge2 : q11EdgeS001G037082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt4 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge8 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge10 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13335916205061944776681 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 1 * 968315809067427367360489 := rfl
  have hBridge15 : (q11EdgeS001G037082P03LogP0 * (q11EdgeS001G037082P03LogY ^ 2)) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13335916205061944776681 : Int) * 968315809067427367360489 = (13335916205061944776681 : Int) * 968315809067427367360489 := rfl
  have hBridge19 : (q11EdgeS001G037082P03LogP0 * (q11EdgeS001G037082P03LogY ^ 2)) = q11EdgeS001G037082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P03LogY ^ 2) 0 q11EdgeS001G037082P03LogP0 q11EdgeS001G037082P03LogP1 q11EdgeS001G037082P03LogP0_exact hBridge19
theorem q11EdgeS001G037082P03LogP2_exact : (q11EdgeS001G037082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P03LogP2 := by
  have hBridge1 : q11EdgeS001G037082P03LogP2 = N3.frac (177846661028433782727314345186568058961375761) (937635506089906452553370651210368337334878319121) := rfl
  have hBridge2 : q11EdgeS001G037082P03LogP1 = N3.frac (13335916205061944776681) (968315809067427367360489) := rfl
  have hBridge3 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt4 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge8 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge10 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge9.trans hBridge8
  have hInt11 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (937635506089906452553370651210368337334878319121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13335916205061944776681 : Int) * (13335916205061944776681 : Int) * (937635506089906452553370651210368337334878319121 : Int) = (177846661028433782727314345186568058961375761 : Int) * 968315809067427367360489 * 968315809067427367360489 := rfl
  have hBridge15 : (q11EdgeS001G037082P03LogP1 * (q11EdgeS001G037082P03LogY ^ 2)) = N3.frac (177846661028433782727314345186568058961375761) (937635506089906452553370651210368337334878319121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (937635506089906452553370651210368337334878319121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (937635506089906452553370651210368337334878319121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177846661028433782727314345186568058961375761 : Int) * 937635506089906452553370651210368337334878319121 = (177846661028433782727314345186568058961375761 : Int) * 937635506089906452553370651210368337334878319121 := rfl
  have hBridge19 : (q11EdgeS001G037082P03LogP1 * (q11EdgeS001G037082P03LogY ^ 2)) = q11EdgeS001G037082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P03LogY ^ 2) 1 q11EdgeS001G037082P03LogP1 q11EdgeS001G037082P03LogP2 q11EdgeS001G037082P03LogP1_exact hBridge19
theorem q11EdgeS001G037082P03LogP3_exact : (q11EdgeS001G037082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P03LogP3 := by
  have hBridge1 : q11EdgeS001G037082P03LogP3 = N3.frac (2371748168825248720543508308564756288069876185907277067319671429241) (907927283689794487057899361130453142915110136267044397770227734788610169) := rfl
  have hBridge2 : q11EdgeS001G037082P03LogP2 = N3.frac (177846661028433782727314345186568058961375761) (937635506089906452553370651210368337334878319121) := rfl
  have hBridge3 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt4 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge8 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge10 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge9.trans hBridge8
  have hInt11 : (937635506089906452553370651210368337334878319121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (907927283689794487057899361130453142915110136267044397770227734788610169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (177846661028433782727314345186568058961375761 : Int) * (13335916205061944776681 : Int) * (907927283689794487057899361130453142915110136267044397770227734788610169 : Int) = (2371748168825248720543508308564756288069876185907277067319671429241 : Int) * 937635506089906452553370651210368337334878319121 * 968315809067427367360489 := rfl
  have hBridge15 : (q11EdgeS001G037082P03LogP2 * (q11EdgeS001G037082P03LogY ^ 2)) = N3.frac (2371748168825248720543508308564756288069876185907277067319671429241) (907927283689794487057899361130453142915110136267044397770227734788610169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (907927283689794487057899361130453142915110136267044397770227734788610169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (907927283689794487057899361130453142915110136267044397770227734788610169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2371748168825248720543508308564756288069876185907277067319671429241 : Int) * 907927283689794487057899361130453142915110136267044397770227734788610169 = (2371748168825248720543508308564756288069876185907277067319671429241 : Int) * 907927283689794487057899361130453142915110136267044397770227734788610169 := rfl
  have hBridge19 : (q11EdgeS001G037082P03LogP2 * (q11EdgeS001G037082P03LogY ^ 2)) = q11EdgeS001G037082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P03LogY ^ 2) 2 q11EdgeS001G037082P03LogP2 q11EdgeS001G037082P03LogP3 q11EdgeS001G037082P03LogP2_exact hBridge19
theorem q11EdgeS001G037082P03LogP4_exact : (q11EdgeS001G037082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P03LogP4 := by
  have hBridge1 : q11EdgeS001G037082P03LogP4 = N3.frac (31629434838962627636113139577849222273065021867876127854352628445798472400327629838329121) (879160342280475000273172535317097944935461171661719840105619015652588194835823632171306314212641) := rfl
  have hBridge2 : q11EdgeS001G037082P03LogP3 = N3.frac (2371748168825248720543508308564756288069876185907277067319671429241) (907927283689794487057899361130453142915110136267044397770227734788610169) := rfl
  have hBridge3 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt4 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge8 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge10 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge9.trans hBridge8
  have hInt11 : (907927283689794487057899361130453142915110136267044397770227734788610169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (879160342280475000273172535317097944935461171661719840105619015652588194835823632171306314212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2371748168825248720543508308564756288069876185907277067319671429241 : Int) * (13335916205061944776681 : Int) * (879160342280475000273172535317097944935461171661719840105619015652588194835823632171306314212641 : Int) = (31629434838962627636113139577849222273065021867876127854352628445798472400327629838329121 : Int) * 907927283689794487057899361130453142915110136267044397770227734788610169 * 968315809067427367360489 := rfl
  have hBridge15 : (q11EdgeS001G037082P03LogP3 * (q11EdgeS001G037082P03LogY ^ 2)) = N3.frac (31629434838962627636113139577849222273065021867876127854352628445798472400327629838329121) (879160342280475000273172535317097944935461171661719840105619015652588194835823632171306314212641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (879160342280475000273172535317097944935461171661719840105619015652588194835823632171306314212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (879160342280475000273172535317097944935461171661719840105619015652588194835823632171306314212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31629434838962627636113139577849222273065021867876127854352628445798472400327629838329121 : Int) * 879160342280475000273172535317097944935461171661719840105619015652588194835823632171306314212641 = (31629434838962627636113139577849222273065021867876127854352628445798472400327629838329121 : Int) * 879160342280475000273172535317097944935461171661719840105619015652588194835823632171306314212641 := rfl
  have hBridge19 : (q11EdgeS001G037082P03LogP3 * (q11EdgeS001G037082P03LogY ^ 2)) = q11EdgeS001G037082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P03LogY ^ 2) 3 q11EdgeS001G037082P03LogP3 q11EdgeS001G037082P03LogP4 q11EdgeS001G037082P03LogP3_exact hBridge19
theorem q11EdgeS001G037082P03LogP5_exact : (q11EdgeS001G037082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P03LogP5 := by
  have hBridge1 : q11EdgeS001G037082P03LogP5 = N3.frac (421807492625872549559467842476290289720014412834483166366511065702376689510674840555784091928875134534524027401) (851304858135314522161511121938247225249040655817740574110947368408564216396720484613925350795480570997204102650447741449) := rfl
  have hBridge2 : q11EdgeS001G037082P03LogP4 = N3.frac (31629434838962627636113139577849222273065021867876127854352628445798472400327629838329121) (879160342280475000273172535317097944935461171661719840105619015652588194835823632171306314212641) := rfl
  have hBridge3 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt4 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge8 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge10 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge9.trans hBridge8
  have hInt11 : (879160342280475000273172535317097944935461171661719840105619015652588194835823632171306314212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (851304858135314522161511121938247225249040655817740574110947368408564216396720484613925350795480570997204102650447741449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31629434838962627636113139577849222273065021867876127854352628445798472400327629838329121 : Int) * (13335916205061944776681 : Int) * (851304858135314522161511121938247225249040655817740574110947368408564216396720484613925350795480570997204102650447741449 : Int) = (421807492625872549559467842476290289720014412834483166366511065702376689510674840555784091928875134534524027401 : Int) * 879160342280475000273172535317097944935461171661719840105619015652588194835823632171306314212641 * 968315809067427367360489 := rfl
  have hBridge15 : (q11EdgeS001G037082P03LogP4 * (q11EdgeS001G037082P03LogY ^ 2)) = N3.frac (421807492625872549559467842476290289720014412834483166366511065702376689510674840555784091928875134534524027401) (851304858135314522161511121938247225249040655817740574110947368408564216396720484613925350795480570997204102650447741449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (851304858135314522161511121938247225249040655817740574110947368408564216396720484613925350795480570997204102650447741449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (851304858135314522161511121938247225249040655817740574110947368408564216396720484613925350795480570997204102650447741449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421807492625872549559467842476290289720014412834483166366511065702376689510674840555784091928875134534524027401 : Int) * 851304858135314522161511121938247225249040655817740574110947368408564216396720484613925350795480570997204102650447741449 = (421807492625872549559467842476290289720014412834483166366511065702376689510674840555784091928875134534524027401 : Int) * 851304858135314522161511121938247225249040655817740574110947368408564216396720484613925350795480570997204102650447741449 := rfl
  have hBridge19 : (q11EdgeS001G037082P03LogP4 * (q11EdgeS001G037082P03LogY ^ 2)) = q11EdgeS001G037082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P03LogY ^ 2) 4 q11EdgeS001G037082P03LogP4 q11EdgeS001G037082P03LogP5 q11EdgeS001G037082P03LogP4_exact hBridge19
theorem q11EdgeS001G037082P03LogP6_exact : (q11EdgeS001G037082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P03LogP6 := by
  have hBridge1 : q11EdgeS001G037082P03LogP6 = N3.frac (5625189376325920506867855041021176343392679808986979123965999290368772298821711169096351106199328941557900653723134854966983669836081) (824331952468328558401530895652686750432022958942041555252911352573410930476691232258089174238252931365619573580997381534939789578360090650208561) := rfl
  have hBridge2 : q11EdgeS001G037082P03LogP5 = N3.frac (421807492625872549559467842476290289720014412834483166366511065702376689510674840555784091928875134534524027401) (851304858135314522161511121938247225249040655817740574110947368408564216396720484613925350795480570997204102650447741449) := rfl
  have hBridge3 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hInt4 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge8 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge10 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge9.trans hBridge8
  have hInt11 : (851304858135314522161511121938247225249040655817740574110947368408564216396720484613925350795480570997204102650447741449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (824331952468328558401530895652686750432022958942041555252911352573410930476691232258089174238252931365619573580997381534939789578360090650208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (421807492625872549559467842476290289720014412834483166366511065702376689510674840555784091928875134534524027401 : Int) * (13335916205061944776681 : Int) * (824331952468328558401530895652686750432022958942041555252911352573410930476691232258089174238252931365619573580997381534939789578360090650208561 : Int) = (5625189376325920506867855041021176343392679808986979123965999290368772298821711169096351106199328941557900653723134854966983669836081 : Int) * 851304858135314522161511121938247225249040655817740574110947368408564216396720484613925350795480570997204102650447741449 * 968315809067427367360489 := rfl
  have hBridge15 : (q11EdgeS001G037082P03LogP5 * (q11EdgeS001G037082P03LogY ^ 2)) = N3.frac (5625189376325920506867855041021176343392679808986979123965999290368772298821711169096351106199328941557900653723134854966983669836081) (824331952468328558401530895652686750432022958942041555252911352573410930476691232258089174238252931365619573580997381534939789578360090650208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (824331952468328558401530895652686750432022958942041555252911352573410930476691232258089174238252931365619573580997381534939789578360090650208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (824331952468328558401530895652686750432022958942041555252911352573410930476691232258089174238252931365619573580997381534939789578360090650208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5625189376325920506867855041021176343392679808986979123965999290368772298821711169096351106199328941557900653723134854966983669836081 : Int) * 824331952468328558401530895652686750432022958942041555252911352573410930476691232258089174238252931365619573580997381534939789578360090650208561 = (5625189376325920506867855041021176343392679808986979123965999290368772298821711169096351106199328941557900653723134854966983669836081 : Int) * 824331952468328558401530895652686750432022958942041555252911352573410930476691232258089174238252931365619573580997381534939789578360090650208561 := rfl
  have hBridge19 : (q11EdgeS001G037082P03LogP5 * (q11EdgeS001G037082P03LogY ^ 2)) = q11EdgeS001G037082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P03LogY ^ 2) 5 q11EdgeS001G037082P03LogP5 q11EdgeS001G037082P03LogP6 q11EdgeS001G037082P03LogP5_exact hBridge19
def q11EdgeS001G037082P03LogPositive : QI := ⟨((632492499747 : Rat) / 549755813888), ((316246249875 : Rat) / 274877906944)⟩
theorem q11EdgeS001G037082P03LogPositive_exact : logPos q11EdgeS001G037082P03LogArgument q11EdgeS001G037082P03LogK = q11EdgeS001G037082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082P03LogArgument q11EdgeS001G037082P03LogK q11EdgeS001G037082P03LogDown q11EdgeS001G037082P03LogUp q11EdgeS001G037082P03LogY q11EdgeS001G037082P03LogH0 q11EdgeS001G037082P03LogP6 q11EdgeS001G037082P03LogPositive
    q11EdgeS001G037082P03LogDown_exact q11EdgeS001G037082P03LogUp_exact q11EdgeS001G037082P03LogY_exact q11EdgeS001G037082P03LogH0_exact q11EdgeS001G037082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P03LogDown = N3.frac (434274576429) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G037082P03LogUp = N3.frac (868549152859) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082P03LogY = N3.frac (-115481237459) (984030390317) := rfl
  have hBridge7 : q11EdgeS001G037082P03LogH0 = N3.frac (423346576877289039829593842557433876764693011691021705174613034515624266756758908139292747129252877466616643580463755809236) (421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255) := rfl
  have hBridge8 : q11EdgeS001G037082P03LogP6 = N3.frac (5625189376325920506867855041021176343392679808986979123965999290368772298821711169096351106199328941557900653723134854966983669836081) (824331952468328558401530895652686750432022958942041555252911352573410930476691232258089174238252931365619573580997381534939789578360090650208561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (434274576429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434274576428 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (984030390317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984030390316 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115481237459 : Int) * 1 < (0 : Int) * 984030390317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115481237458 rfl
  have hBridge16 : q11EdgeS001G037082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G037082P03LogY) = N3.frac (115481237459) (984030390317) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115481237459) (984030390317))
  have hInt18 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115481237459 : Int) * (423346576877289039829593842557433876764693011691021705174613034515624266756758908139292747129252877466616643580463755809236 : Int) * (414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835 : Int) = (-48888586571821014312739435427899281368354456350328740673592576897335368994960035264047233579549692107981386962637102957949373221371324 : Int) * 984030390317 * 421395904776980688469948005359432376498275124629781584184918947362239287116376639883893048643762882643616030811971632017255 := rfl
  have hBridge22 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogH0) = N3.frac (-48888586571821014312739435427899281368354456350328740673592576897335368994960035264047233579549692107981386962637102957949373221371324) (414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-48888586571821014312739435427899281368354456350328740673592576897335368994960035264047233579549692107981386962637102957949373221371324 : Int) * (414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835 : Int) = (-97777173143642028625478870855798562736708912700657481347185153794670737989920070528094467159099384215962773925274205915898746442742648 : Int) * 1 * 414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogH0)) = N3.frac (-97777173143642028625478870855798562736708912700657481347185153794670737989920070528094467159099384215962773925274205915898746442742648) (414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (824331952468328558401530895652686750432022958942041555252911352573410930476691232258089174238252931365619573580997381534939789578360090650208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (811167692938184042904456376859447941497357920663642416996356079923413960313012624149619191406260253203880040825443954765981769711887528859300232598284903837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115481237459 : Int) * (5625189376325920506867855041021176343392679808986979123965999290368772298821711169096351106199328941557900653723134854966983669836081 : Int) * (811167692938184042904456376859447941497357920663642416996356079923413960313012624149619191406260253203880040825443954765981769711887528859300232598284903837 : Int) = (649603830119337739030364408326156651158843382703980098453793361893301685518531333423128224545442032486499058790132668628321766781315725566958179 : Int) * 984030390317 * 824331952468328558401530895652686750432022958942041555252911352573410930476691232258089174238252931365619573580997381534939789578360090650208561 := rfl
  have hBridge32 : ((-q11EdgeS001G037082P03LogY) * q11EdgeS001G037082P03LogP6) = N3.frac (649603830119337739030364408326156651158843382703980098453793361893301685518531333423128224545442032486499058790132668628321766781315725566958179) (811167692938184042904456376859447941497357920663642416996356079923413960313012624149619191406260253203880040825443954765981769711887528859300232598284903837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (984030390317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115481237459 : Int) * (-115481237459 : Int) * (968315809067427367360489 : Int) = (13335916205061944776681 : Int) * 984030390317 * 984030390317 := rfl
  have hBridge37 : (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) = N3.frac (13335916205061944776681) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G037082P03LogY ^ 2) = (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogY) := pow_two q11EdgeS001G037082P03LogY
  have hBridge39 : (q11EdgeS001G037082P03LogY ^ 2) = N3.frac (13335916205061944776681) (968315809067427367360489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 968315809067427367360489 - (13335916205061944776681 : Int) * 1) * (968315809067427367360489 : Int) = (954979892862365422583808 : Int) * 1 * 968315809067427367360489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G037082P03LogY ^ 2)) = N3.frac (954979892862365422583808) (968315809067427367360489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (811167692938184042904456376859447941497357920663642416996356079923413960313012624149619191406260253203880040825443954765981769711887528859300232598284903837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (968315809067427367360489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (799996064550028947988218309253658978665122798224220757405490429030182734534585002618502314831998198185944649941205581929734827730033198689432434797459800064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (954979892862365422583808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (649603830119337739030364408326156651158843382703980098453793361893301685518531333423128224545442032486499058790132668628321766781315725566958179 : Int) * 968315809067427367360489 * (799996064550028947988218309253658978665122798224220757405490429030182734534585002618502314831998198185944649941205581929734827730033198689432434797459800064 : Int) = (649603830119337739030364408326156651158843382703980098453793361893301685518531333423128224545442032486499058790132668628321766781315725566958179 : Int) * 811167692938184042904456376859447941497357920663642416996356079923413960313012624149619191406260253203880040825443954765981769711887528859300232598284903837 * (954979892862365422583808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G037082P03LogY) * q11EdgeS001G037082P03LogP6) / ((1 : Rat) - (q11EdgeS001G037082P03LogY ^ 2))) = N3.frac (649603830119337739030364408326156651158843382703980098453793361893301685518531333423128224545442032486499058790132668628321766781315725566958179) (799996064550028947988218309253658978665122798224220757405490429030182734534585002618502314831998198185944649941205581929734827730033198689432434797459800064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (799996064550028947988218309253658978665122798224220757405490429030182734534585002618502314831998198185944649941205581929734827730033198689432434797459800064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (399998032275014473994109154626829489332561399112110378702745214515091367267292501309251157415999099092972324970602790964867413865016599344716217398729900032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (649603830119337739030364408326156651158843382703980098453793361893301685518531333423128224545442032486499058790132668628321766781315725566958179 : Int) * (399998032275014473994109154626829489332561399112110378702745214515091367267292501309251157415999099092972324970602790964867413865016599344716217398729900032 : Int) = (649603830119337739030364408326156651158843382703980098453793361893301685518531333423128224545442032486499058790132668628321766781315725566958179 : Int) * 1 * 799996064550028947988218309253658978665122798224220757405490429030182734534585002618502314831998198185944649941205581929734827730033198689432434797459800064 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G037082P03LogY) * q11EdgeS001G037082P03LogP6) / ((1 : Rat) - (q11EdgeS001G037082P03LogY ^ 2)))) = N3.frac (649603830119337739030364408326156651158843382703980098453793361893301685518531333423128224545442032486499058790132668628321766781315725566958179) (399998032275014473994109154626829489332561399112110378702745214515091367267292501309251157415999099092972324970602790964867413865016599344716217398729900032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G037082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G037082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G037082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G037082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((868549152859 : Int) * 549755813888 - (434274576429 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G037082P03LogUp - q11EdgeS001G037082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (868549152858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (434274576429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (868549152858 : Int) = (1 : Int) * 1099511627776 * (434274576429 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G037082P03LogUp - q11EdgeS001G037082P03LogDown) / q11EdgeS001G037082P03LogDown) = N3.frac (1) (868549152858) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (399998032275014473994109154626829489332561399112110378702745214515091367267292501309251157415999099092972324970602790964867413865016599344716217398729900032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-97777173143642028625478870855798562736708912700657481347185153794670737989920070528094467159099384215962773925274205915898746442742648 : Int) * 399998032275014473994109154626829489332561399112110378702745214515091367267292501309251157415999099092972324970602790964867413865016599344716217398729900032 - (649603830119337739030364408326156651158843382703980098453793361893301685518531333423128224545442032486499058790132668628321766781315725566958179 : Int) * 414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835) * (65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280 : Int) = (-15562539055623887668717647571830508607621365718162678086876673076279200584010356215750561800855396376752379737316463546144243245485533218777216068578907406799 : Int) * 414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835 * 399998032275014473994109154626829489332561399112110378702745214515091367267292501309251157415999099092972324970602790964867413865016599344716217398729900032 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P03LogY) * q11EdgeS001G037082P03LogP6) / ((1 : Rat) - (q11EdgeS001G037082P03LogY ^ 2))))) = N3.frac (-15562539055623887668717647571830508607621365718162678086876673076279200584010356215750561800855396376752379737316463546144243245485533218777216068578907406799) (65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G037082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6294219524896372624304581691115080427157652936315366028399749793528564033422781249621051881183610091241877901091524172706901863835119141757791125372928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15562539055623887668717647571830508607621365718162678086876673076279200584010356215750561800855396376752379737316463546144243245485533218777216068578907406799 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280) * (6294219524896372624304581691115080427157652936315366028399749793528564033422781249621051881183610091241877901091524172706901863835119141757791125372928000000000000000000000 : Int) = (7241481655472790500637850577445306137043262509520614050611996642990646345516190221886002646474244004529862793009532419037614143743402377460972127296350392914226496100916577 : Int) * 65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P03LogY) * q11EdgeS001G037082P03LogP6) / ((1 : Rat) - (q11EdgeS001G037082P03LogY ^ 2))))) + ((q11EdgeS001G037082P03LogK : Rat) * L2.lo)) = N3.frac (7241481655472790500637850577445306137043262509520614050611996642990646345516190221886002646474244004529862793009532419037614143743402377460972127296350392914226496100916577) (6294219524896372624304581691115080427157652936315366028399749793528564033422781249621051881183610091241877901091524172706901863835119141757791125372928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (399998032275014473994109154626829489332561399112110378702745214515091367267292501309251157415999099092972324970602790964867413865016599344716217398729900032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-97777173143642028625478870855798562736708912700657481347185153794670737989920070528094467159099384215962773925274205915898746442742648 : Int) * 399998032275014473994109154626829489332561399112110378702745214515091367267292501309251157415999099092972324970602790964867413865016599344716217398729900032 + (649603830119337739030364408326156651158843382703980098453793361893301685518531333423128224545442032486499058790132668628321766781315725566958179 : Int) * 414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835) * (65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280 : Int) = (-15562539055409518404778266117950488352873734023280259770584359643789448774585566659529446460825764062652383866595918856743499464838187035739381879141811207729 : Int) * 414666376655677671711854317238537849323164568566695792407944386077873103288279934347728226218405056895394547608182743490270931728919835 * 399998032275014473994109154626829489332561399112110378702745214515091367267292501309251157415999099092972324970602790964867413865016599344716217398729900032 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P03LogY) * q11EdgeS001G037082P03LogP6) / ((1 : Rat) - (q11EdgeS001G037082P03LogY ^ 2))))) = N3.frac (-15562539055409518404778266117950488352873734023280259770584359643789448774585566659529446460825764062652383866595918856743499464838187035739381879141811207729) (65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (868549152858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15562539055409518404778266117950488352873734023280259770584359643789448774585566659529446460825764062652383866595918856743499464838187035739381879141811207729 : Int) * 868549152858 + (1 : Int) * 65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280) * (65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280 : Int) = (-15562539055333529987648156103967775238076681048615676621476310234800737255490472784847368919359459216849540582429657998077094775546143492445295076849300651569 : Int) * 65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280 * 868549152858 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P03LogY) * q11EdgeS001G037082P03LogP6) / ((1 : Rat) - (q11EdgeS001G037082P03LogY ^ 2))))) + ((q11EdgeS001G037082P03LogUp - q11EdgeS001G037082P03LogDown) / q11EdgeS001G037082P03LogDown)) = N3.frac (-15562539055333529987648156103967775238076681048615676621476310234800737255490472784847368919359459216849540582429657998077094775546143492445295076849300651569) (65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G037082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6294219524896372624304581691115080427157652936315366028399749793528564033422781249621051881183610091241877901091524172706901863835119141757791125372928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15562539055333529987648156103967775238076681048615676621476310234800737255490472784847368919359459216849540582429657998077094775546143492445295076849300651569 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280) * (6294219524896372624304581691115080427157652936315366028399749793528564033422781249621051881183610091241877901091524172706901863835119141757791125372928000000000000000000000 : Int) = (7241481655500481166951164139696729795982885454407189291403327753295045812363780606530813612269202470614809619642421713735168668849802738269375832731632359411052320050881183 : Int) * 65999675325377388209028010513426865739872630853498212485952960394990075599103262716026440973639851350340433620149460509203123287727738891878175870790433505280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P03LogY) * q11EdgeS001G037082P03LogP6) / ((1 : Rat) - (q11EdgeS001G037082P03LogY ^ 2))))) + ((q11EdgeS001G037082P03LogUp - q11EdgeS001G037082P03LogDown) / q11EdgeS001G037082P03LogDown)) + ((q11EdgeS001G037082P03LogK : Rat) * L2.hi)) = N3.frac (7241481655500481166951164139696729795982885454407189291403327753295045812363780606530813612269202470614809619642421713735168668849802738269375832731632359411052320050881183) (6294219524896372624304581691115080427157652936315366028399749793528564033422781249621051881183610091241877901091524172706901863835119141757791125372928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6294219524896372624304581691115080427157652936315366028399749793528564033422781249621051881183610091241877901091524172706901863835119141757791125372928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1264984999494 : Int) * 6294219524896372624304581691115080427157652936315366028399749793528564033422781249621051881183610091241877901091524172706901863835119141757791125372928000000000000000000000 ≤ (7241481655472790500637850577445306137043262509520614050611996642990646345516190221886002646474244004529862793009532419037614143743402377460972127296350392914226496100916577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2768257674986332047658423907287190073564142555770995731635925806988491687974388923943133288937946599977256281361035724932949666752716594544685815879919075867702742852042752 rfl
  have hInt115 : (7241481655472790500637850577445306137043262509520614050611996642990646345516190221886002646474244004529862793009532419037614143743402377460972127296350392914226496100916577 : Int) * 1099511627776 < ((1264984999494 : Int)+1) * 6294219524896372624304581691115080427157652936315366028399749793528564033422781249621051881183610091241877901091524172706901863835119141757791125372928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3525961849910040576646157783827890353593510380544370296763823986540072345448392325677918592245663491264621619730488447773952197082402547213105309493008924132297257147957247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P03LogY) * q11EdgeS001G037082P03LogP6) / ((1 : Rat) - (q11EdgeS001G037082P03LogY ^ 2))))) + ((q11EdgeS001G037082P03LogK : Rat) * L2.lo))) = N3.frac (1264984999494) 1099511627776 := root129_rdn_cert (1264984999494 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6294219524896372624304581691115080427157652936315366028399749793528564033422781249621051881183610091241877901091524172706901863835119141757791125372928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1264984999500 : Int)-1) * 6294219524896372624304581691115080427157652936315366028399749793528564033422781249621051881183610091241877901091524172706901863835119141757791125372928000000000000000000000 < (7241481655500481166951164139696729795982885454407189291403327753295045812363780606530813612269202470614809619642421713735168668849802738269375832731632359411052320050881183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1743369642857912577495450065814466173692956566569789030216841487086322644962543268867314782391871385301644366816156367651360655978794309052623793478537104245692663498539007 rfl
  have hInt119 : (7241481655500481166951164139696729795982885454407189291403327753295045812363780606530813612269202470614809619642421713735168668849802738269375832731632359411052320050881183 : Int) * 1099511627776 ≤ (1264984999500 : Int) * 6294219524896372624304581691115080427157652936315366028399749793528564033422781249621051881183610091241877901091524172706901863835119141757791125372928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4550849882038460046809131625300614253464696369745576998182908306442241388460237980753737098791738705940233534275367805055541207856324832705167331894390895754307336501460992 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P03LogY) * q11EdgeS001G037082P03LogP6) / ((1 : Rat) - (q11EdgeS001G037082P03LogY ^ 2))))) + ((q11EdgeS001G037082P03LogUp - q11EdgeS001G037082P03LogDown) / q11EdgeS001G037082P03LogDown)) + ((q11EdgeS001G037082P03LogK : Rat) * L2.hi))) = N3.frac (1264984999500) 1099511627776 := root129_rup_cert (1264984999500 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G037082P03LogPositive.lo = N3.frac (632492499747) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G037082P03LogPositive.hi = N3.frac (316246249875) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1264984999494 : Int) * 549755813888 = (632492499747 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P03LogY) * q11EdgeS001G037082P03LogP6) / ((1 : Rat) - (q11EdgeS001G037082P03LogY ^ 2))))) + ((q11EdgeS001G037082P03LogK : Rat) * L2.lo))) = q11EdgeS001G037082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1264984999500 : Int) * 274877906944 = (316246249875 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G037082P03LogY * q11EdgeS001G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P03LogY) * q11EdgeS001G037082P03LogP6) / ((1 : Rat) - (q11EdgeS001G037082P03LogY ^ 2))))) + ((q11EdgeS001G037082P03LogUp - q11EdgeS001G037082P03LogDown) / q11EdgeS001G037082P03LogDown)) + ((q11EdgeS001G037082P03LogK : Rat) * L2.hi))) = q11EdgeS001G037082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G037082P03LogValue : QI := ⟨((632492499747 : Rat) / 549755813888), ((316246249875 : Rat) / 274877906944)⟩
theorem q11EdgeS001G037082P03LogValue_exact : logI q11EdgeS001G037082P03LogArgument = q11EdgeS001G037082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082P03LogArgument q11EdgeS001G037082P03LogK q11EdgeS001G037082P03LogPositive q11EdgeS001G037082P03LogValue q11EdgeS001G037082P03LogK_exact q11EdgeS001G037082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P03LogArgument = N3.frac (1213907117014252558778646082954442853681) (384176585114641156801412535711751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384176585114641156801412535711751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384176585114641156801412535711751562499 rfl
  have hInt7 : (0 : Int) * 384176585114641156801412535711751562500 < (1213907117014252558778646082954442853681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1213907117014252558778646082954442853680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P03LogPositive.lo = N3.frac (632492499747) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G037082P03LogPositive.hi = N3.frac (316246249875) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G037082P03LogValue.lo = N3.frac (632492499747) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G037082P03LogValue.hi = N3.frac (316246249875) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (632492499747 : Int) * 549755813888 = (632492499747 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G037082P03LogPositive.lo = q11EdgeS001G037082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316246249875 : Int) * 274877906944 = (316246249875 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G037082P03LogPositive.hi = q11EdgeS001G037082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082P03AtanMagnitude : Rat := ((11579781924812004653 : Rat) / 887253701562500000)
def q11EdgeS001G037082P03AtanReduced : Rat := ((887253701562500000 : Rat) / 11579781924812004653)
def q11EdgeS001G037082P03AtanRatio : Rat := ((887253701562500000 : Rat) / 11579781924812004653)
def q11EdgeS001G037082P03AtanDown : Rat := ((42122803693 : Rat) / 549755813888)
def q11EdgeS001G037082P03AtanUp : Rat := ((84245607387 : Rat) / 1099511627776)
def q11EdgeS001G037082P03AtanIndex : Nat := 0
theorem q11EdgeS001G037082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082P03AtanArgument = q11EdgeS001G037082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082P03AtanArgument = N3.frac (11579781924812004653) (887253701562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (887253701562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 887253701562499999 rfl
  have hInt5 : (0 : Int) * 887253701562500000 ≤ (11579781924812004653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11579781924812004653 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082P03AtanMagnitude = N3.frac (11579781924812004653) (887253701562500000) := rfl
  have hInt8 : (887253701562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (887253701562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11579781924812004653 : Int) * 887253701562500000 = (11579781924812004653 : Int) * 887253701562500000 := rfl
  have hBridge11 : q11EdgeS001G037082P03AtanArgument = q11EdgeS001G037082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082P03AtanMagnitude = q11EdgeS001G037082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G037082P03AtanMagnitude = N3.frac (11579781924812004653) (887253701562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (887253701562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 887253701562499999 rfl
  have hInt5 : (1 : Int) * 887253701562500000 < (11579781924812004653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10692528223249504652 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (887253701562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11579781924812004653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11579781924812004653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 887253701562500000 * (11579781924812004653 : Int) = (887253701562500000 : Int) * 1 * (11579781924812004653 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082P03AtanMagnitude) = N3.frac (887253701562500000) (11579781924812004653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082P03AtanReduced = N3.frac (887253701562500000) (11579781924812004653) := rfl
  have hInt14 : (11579781924812004653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11579781924812004653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (887253701562500000 : Int) * 11579781924812004653 = (887253701562500000 : Int) * 11579781924812004653 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082P03AtanMagnitude) = q11EdgeS001G037082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082P03AtanIndex_exact : atIdx q11EdgeS001G037082P03AtanReduced = q11EdgeS001G037082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G037082P03AtanReduced = N3.frac (887253701562500000) (11579781924812004653) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11579781924812004653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11579781924812004652 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (887253701562500000 : Int) * 8 < (1 : Int) * 11579781924812004653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4481752312312004652 rfl
  have hBridge13 : q11EdgeS001G037082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082P03AtanIndex]
theorem q11EdgeS001G037082P03AtanRatio_exact : (q11EdgeS001G037082P03AtanReduced - (q11EdgeS001G037082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082P03AtanReduced * ((q11EdgeS001G037082P03AtanIndex : Rat) / 4)) = q11EdgeS001G037082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G037082P03AtanReduced = N3.frac (887253701562500000) (11579781924812004653) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11579781924812004653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11579781924812004653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((887253701562500000 : Int) * 1 - (0 : Int) * 11579781924812004653) * (11579781924812004653 : Int) = (887253701562500000 : Int) * 11579781924812004653 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082P03AtanReduced - ((q11EdgeS001G037082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (887253701562500000) (11579781924812004653) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11579781924812004653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (887253701562500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11579781924812004653 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082P03AtanReduced * ((q11EdgeS001G037082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082P03AtanReduced * ((q11EdgeS001G037082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11579781924812004653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11579781924812004653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (887253701562500000 : Int) * 1 * (11579781924812004653 : Int) = (887253701562500000 : Int) * 11579781924812004653 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P03AtanReduced - ((q11EdgeS001G037082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P03AtanReduced * ((q11EdgeS001G037082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (887253701562500000) (11579781924812004653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082P03AtanRatio = N3.frac (887253701562500000) (11579781924812004653) := rfl
  have hInt35 : (11579781924812004653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11579781924812004653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (887253701562500000 : Int) * 11579781924812004653 = (887253701562500000 : Int) * 11579781924812004653 := rfl
  have hBridge38 : ((q11EdgeS001G037082P03AtanReduced - ((q11EdgeS001G037082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P03AtanReduced * ((q11EdgeS001G037082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082P03AtanDown_exact : rdn q11EdgeS001G037082P03AtanRatio = q11EdgeS001G037082P03AtanDown := by
  have hBridge1 : q11EdgeS001G037082P03AtanRatio = N3.frac (887253701562500000) (11579781924812004653) := rfl
  have hInt2 : 0 < (11579781924812004653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84245607386 : Int) * 11579781924812004653 ≤ (887253701562500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2054173743756832942 rfl
  have hInt4 : (887253701562500000 : Int) * 1099511627776 < ((84245607386 : Int)+1) * 11579781924812004653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9525608181055171710 rfl
  have hBridge5 : (rdn q11EdgeS001G037082P03AtanRatio) = N3.frac (84245607386) 1099511627776 := root129_rdn_cert (84245607386 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84245607386 : Int) * 549755813888 = (42122803693 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082P03AtanRatio) = q11EdgeS001G037082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082P03AtanUp_exact : rup q11EdgeS001G037082P03AtanRatio = q11EdgeS001G037082P03AtanUp := by
  have hBridge1 : q11EdgeS001G037082P03AtanRatio = N3.frac (887253701562500000) (11579781924812004653) := rfl
  have hInt2 : 0 < (11579781924812004653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84245607387 : Int)-1) * 11579781924812004653 < (887253701562500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2054173743756832941 rfl
  have hInt4 : (887253701562500000 : Int) * 1099511627776 ≤ (84245607387 : Int) * 11579781924812004653 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9525608181055171711 rfl
  have hBridge5 : (rup q11EdgeS001G037082P03AtanRatio) = N3.frac (84245607387) 1099511627776 := root129_rup_cert (84245607387 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P03AtanUp = N3.frac (84245607387) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84245607387 : Int) * 1099511627776 = (84245607387 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082P03AtanRatio) = q11EdgeS001G037082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082P03AtanH0 : Rat := ((8720749698284796171634964346301834947526654723754022895532635067741388193064744304348646693772881038356644705696298016877 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G037082P03AtanH1 : Rat := ((9603168605932652682275319925129713775984230576254047470606767079637926386886092415476087098413467 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G037082P03AtanH2 : Rat := ((19051778716372084114842761464076359796347265245831239476561581676872807837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G037082P03AtanH3 : Rat := ((9001947814943968732670642875822929107225021005615 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G037082P03AtanH4 : Rat := ((3308577028621599100497743 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G037082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P03AtanP1 : Rat := ((1774330590959014438249 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G037082P03AtanP2 : Rat := ((3148249046012965408993442166590045034186001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G037082P03AtanP3 : Rat := ((5586034590298338352118999720453107365551038838406089749994752249 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G037082P03AtanP4 : Rat := ((9911472055721546788989376344276931934961645213182405691653538903003891088772664372001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G037082P03AtanP5 : Rat := ((17586228069902169795558586052880948256785928684173064455971946401306385766834888262205007524171555379066249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G037082P03AtanP6 : Rat := ((31203782444009524809009670241647856698894797146442710317572739828019141199787730388779935162830974225824493708216723038890558001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G037082P03AtanH6_exact : hsum (-q11EdgeS001G037082P03AtanDown ^ 2) 6 0 = q11EdgeS001G037082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge8 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (-1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082P03AtanH5_exact : hsum (-q11EdgeS001G037082P03AtanDown ^ 2) 5 1 = q11EdgeS001G037082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge8 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (-1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1774330590959014438249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH6)) = q11EdgeS001G037082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P03AtanDown ^ 2) 5 0 q11EdgeS001G037082P03AtanH6 q11EdgeS001G037082P03AtanH5 q11EdgeS001G037082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6af9ad57b725b8d3 : q11EdgeS001G037082P03AtanH4 = N3.frac (3308577028621599100497743) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanH4_exact : hsum (-q11EdgeS001G037082P03AtanDown ^ 2) 4 2 = q11EdgeS001G037082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge8 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (-1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P03AtanH4 = N3.frac (3308577028621599100497743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6af9ad57b725b8d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1774330590959014438249 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1774330590959014438249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH5) = N3.frac (-1774330590959014438249) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1774330590959014438249 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308577028621599100497743 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH5)) = N3.frac (3308577028621599100497743) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308577028621599100497743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308577028621599100497743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH5)) = q11EdgeS001G037082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P03AtanDown ^ 2) 4 1 q11EdgeS001G037082P03AtanH5 q11EdgeS001G037082P03AtanH4 q11EdgeS001G037082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fd6f88722d1a4c3c : q11EdgeS001G037082P03AtanH3 = N3.frac (9001947814943968732670642875822929107225021005615) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanH3_exact : hsum (-q11EdgeS001G037082P03AtanDown ^ 2) 3 3 = q11EdgeS001G037082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge8 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (-1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P03AtanH3 = N3.frac (9001947814943968732670642875822929107225021005615) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fd6f88722d1a4c3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P03AtanH4 = N3.frac (3308577028621599100497743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6af9ad57b725b8d3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1774330590959014438249 : Int) * (3308577028621599100497743 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5870509434427581959236718087010296699437372007 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH4) = N3.frac (-5870509434427581959236718087010296699437372007) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5870509434427581959236718087010296699437372007 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9001947814943968732670642875822929107225021005615 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH4)) = N3.frac (9001947814943968732670642875822929107225021005615) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9001947814943968732670642875822929107225021005615 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9001947814943968732670642875822929107225021005615 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH4)) = q11EdgeS001G037082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P03AtanDown ^ 2) 3 2 q11EdgeS001G037082P03AtanH4 q11EdgeS001G037082P03AtanH3 q11EdgeS001G037082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eac964670bc6b8f3 : q11EdgeS001G037082P03AtanH2 = N3.frac (19051778716372084114842761464076359796347265245831239476561581676872807837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanH2_exact : hsum (-q11EdgeS001G037082P03AtanDown ^ 2) 2 4 = q11EdgeS001G037082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge8 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (-1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P03AtanH2 = N3.frac (19051778716372084114842761464076359796347265245831239476561581676872807837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eac964670bc6b8f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P03AtanH3 = N3.frac (9001947814943968732670642875822929107225021005615) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fd6f88722d1a4c3c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1774330590959014438249 : Int) * (9001947814943968732670642875822929107225021005615 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-15972431386271740785276357231110951569441765005014410869787094299768135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH3) = N3.frac (-15972431386271740785276357231110951569441765005014410869787094299768135) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-15972431386271740785276357231110951569441765005014410869787094299768135 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19051778716372084114842761464076359796347265245831239476561581676872807837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH3)) = N3.frac (19051778716372084114842761464076359796347265245831239476561581676872807837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19051778716372084114842761464076359796347265245831239476561581676872807837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19051778716372084114842761464076359796347265245831239476561581676872807837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH3)) = q11EdgeS001G037082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P03AtanDown ^ 2) 2 3 q11EdgeS001G037082P03AtanH3 q11EdgeS001G037082P03AtanH2 q11EdgeS001G037082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c023b60b16fb1294 : q11EdgeS001G037082P03AtanH1 = N3.frac (9603168605932652682275319925129713775984230576254047470606767079637926386886092415476087098413467) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanH1_exact : hsum (-q11EdgeS001G037082P03AtanDown ^ 2) 1 5 = q11EdgeS001G037082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge8 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (-1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P03AtanH1 = N3.frac (9603168605932652682275319925129713775984230576254047470606767079637926386886092415476087098413467) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c023b60b16fb1294
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P03AtanH2 = N3.frac (19051778716372084114842761464076359796347265245831239476561581676872807837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eac964670bc6b8f3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1774330590959014438249 : Int) * (19051778716372084114842761464076359796347265245831239476561581676872807837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-33804153788640853530344413252445178570940217972257018802737049403729016538281941072823879757413 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH2) = N3.frac (-33804153788640853530344413252445178570940217972257018802737049403729016538281941072823879757413) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-33804153788640853530344413252445178570940217972257018802737049403729016538281941072823879757413 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9603168605932652682275319925129713775984230576254047470606767079637926386886092415476087098413467 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH2)) = N3.frac (9603168605932652682275319925129713775984230576254047470606767079637926386886092415476087098413467) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9603168605932652682275319925129713775984230576254047470606767079637926386886092415476087098413467 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9603168605932652682275319925129713775984230576254047470606767079637926386886092415476087098413467 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH2)) = q11EdgeS001G037082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P03AtanDown ^ 2) 1 4 q11EdgeS001G037082P03AtanH2 q11EdgeS001G037082P03AtanH1 q11EdgeS001G037082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4a6d4320fc06118b : q11EdgeS001G037082P03AtanH0 = N3.frac (8720749698284796171634964346301834947526654723754022895532635067741388193064744304348646693772881038356644705696298016877) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanH0_exact : hsum (-q11EdgeS001G037082P03AtanDown ^ 2) 0 6 = q11EdgeS001G037082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge8 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (-1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P03AtanH0 = N3.frac (8720749698284796171634964346301834947526654723754022895532635067741388193064744304348646693772881038356644705696298016877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4a6d4320fc06118b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P03AtanH1 = N3.frac (9603168605932652682275319925129713775984230576254047470606767079637926386886092415476087098413467) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c023b60b16fb1294
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1774330590959014438249 : Int) * (9603168605932652682275319925129713775984230576254047470606767079637926386886092415476087098413467 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17039195827643538480035586306012849887828256864394557551578477584143066982477120838580990910397854148633117434141499283 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH1) = N3.frac (-17039195827643538480035586306012849887828256864394557551578477584143066982477120838580990910397854148633117434141499283) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17039195827643538480035586306012849887828256864394557551578477584143066982477120838580990910397854148633117434141499283 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8720749698284796171634964346301834947526654723754022895532635067741388193064744304348646693772881038356644705696298016877 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH1)) = N3.frac (8720749698284796171634964346301834947526654723754022895532635067741388193064744304348646693772881038356644705696298016877) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8720749698284796171634964346301834947526654723754022895532635067741388193064744304348646693772881038356644705696298016877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8720749698284796171634964346301834947526654723754022895532635067741388193064744304348646693772881038356644705696298016877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P03AtanDown ^ 2)) * q11EdgeS001G037082P03AtanH1)) = q11EdgeS001G037082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P03AtanDown ^ 2) 0 5 q11EdgeS001G037082P03AtanH1 q11EdgeS001G037082P03AtanH0 q11EdgeS001G037082P03AtanH1_exact hBridge33
theorem q11EdgeS001G037082P03AtanP0_exact : (q11EdgeS001G037082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G037082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cd35419ef59d5266 : q11EdgeS001G037082P03AtanP1 = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanP1_exact : (q11EdgeS001G037082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G037082P03AtanP1 = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd35419ef59d5266
  have hBridge2 : q11EdgeS001G037082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge10 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1774330590959014438249 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P03AtanP0 * (q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1774330590959014438249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1774330590959014438249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P03AtanP0 * (q11EdgeS001G037082P03AtanDown ^ 2)) = q11EdgeS001G037082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P03AtanDown ^ 2) 0 q11EdgeS001G037082P03AtanP0 q11EdgeS001G037082P03AtanP1 q11EdgeS001G037082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c1144327c6d02b7f : q11EdgeS001G037082P03AtanP2 = N3.frac (3148249046012965408993442166590045034186001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanP2_exact : (q11EdgeS001G037082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G037082P03AtanP2 = N3.frac (3148249046012965408993442166590045034186001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c1144327c6d02b7f
  have hBridge2 : q11EdgeS001G037082P03AtanP1 = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd35419ef59d5266
  have hBridge3 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge10 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1774330590959014438249 : Int) * (1774330590959014438249 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3148249046012965408993442166590045034186001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P03AtanP1 * (q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (3148249046012965408993442166590045034186001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3148249046012965408993442166590045034186001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3148249046012965408993442166590045034186001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P03AtanP1 * (q11EdgeS001G037082P03AtanDown ^ 2)) = q11EdgeS001G037082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P03AtanDown ^ 2) 1 q11EdgeS001G037082P03AtanP1 q11EdgeS001G037082P03AtanP2 q11EdgeS001G037082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_62eed01642525779 : q11EdgeS001G037082P03AtanP3 = N3.frac (5586034590298338352118999720453107365551038838406089749994752249) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanP3_exact : (q11EdgeS001G037082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G037082P03AtanP3 = N3.frac (5586034590298338352118999720453107365551038838406089749994752249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_62eed01642525779
  have hBridge2 : q11EdgeS001G037082P03AtanP2 = N3.frac (3148249046012965408993442166590045034186001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c1144327c6d02b7f
  have hBridge3 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge10 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3148249046012965408993442166590045034186001 : Int) * (1774330590959014438249 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5586034590298338352118999720453107365551038838406089749994752249 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P03AtanP2 * (q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (5586034590298338352118999720453107365551038838406089749994752249) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5586034590298338352118999720453107365551038838406089749994752249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5586034590298338352118999720453107365551038838406089749994752249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P03AtanP2 * (q11EdgeS001G037082P03AtanDown ^ 2)) = q11EdgeS001G037082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P03AtanDown ^ 2) 2 q11EdgeS001G037082P03AtanP2 q11EdgeS001G037082P03AtanP3 q11EdgeS001G037082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3f8c936bb7055ecc : q11EdgeS001G037082P03AtanP4 = N3.frac (9911472055721546788989376344276931934961645213182405691653538903003891088772664372001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanP4_exact : (q11EdgeS001G037082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G037082P03AtanP4 = N3.frac (9911472055721546788989376344276931934961645213182405691653538903003891088772664372001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3f8c936bb7055ecc
  have hBridge2 : q11EdgeS001G037082P03AtanP3 = N3.frac (5586034590298338352118999720453107365551038838406089749994752249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_62eed01642525779
  have hBridge3 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge10 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5586034590298338352118999720453107365551038838406089749994752249 : Int) * (1774330590959014438249 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9911472055721546788989376344276931934961645213182405691653538903003891088772664372001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P03AtanP3 * (q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (9911472055721546788989376344276931934961645213182405691653538903003891088772664372001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9911472055721546788989376344276931934961645213182405691653538903003891088772664372001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9911472055721546788989376344276931934961645213182405691653538903003891088772664372001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P03AtanP3 * (q11EdgeS001G037082P03AtanDown ^ 2)) = q11EdgeS001G037082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P03AtanDown ^ 2) 3 q11EdgeS001G037082P03AtanP3 q11EdgeS001G037082P03AtanP4 q11EdgeS001G037082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ea639a2f6b96425 : q11EdgeS001G037082P03AtanP5 = N3.frac (17586228069902169795558586052880948256785928684173064455971946401306385766834888262205007524171555379066249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanP5_exact : (q11EdgeS001G037082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G037082P03AtanP5 = N3.frac (17586228069902169795558586052880948256785928684173064455971946401306385766834888262205007524171555379066249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3ea639a2f6b96425
  have hBridge2 : q11EdgeS001G037082P03AtanP4 = N3.frac (9911472055721546788989376344276931934961645213182405691653538903003891088772664372001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3f8c936bb7055ecc
  have hBridge3 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge10 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9911472055721546788989376344276931934961645213182405691653538903003891088772664372001 : Int) * (1774330590959014438249 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (17586228069902169795558586052880948256785928684173064455971946401306385766834888262205007524171555379066249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P03AtanP4 * (q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (17586228069902169795558586052880948256785928684173064455971946401306385766834888262205007524171555379066249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17586228069902169795558586052880948256785928684173064455971946401306385766834888262205007524171555379066249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (17586228069902169795558586052880948256785928684173064455971946401306385766834888262205007524171555379066249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P03AtanP4 * (q11EdgeS001G037082P03AtanDown ^ 2)) = q11EdgeS001G037082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P03AtanDown ^ 2) 4 q11EdgeS001G037082P03AtanP4 q11EdgeS001G037082P03AtanP5 q11EdgeS001G037082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7d7559b8e5e4e613 : q11EdgeS001G037082P03AtanP6 = N3.frac (31203782444009524809009670241647856698894797146442710317572739828019141199787730388779935162830974225824493708216723038890558001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanP6_exact : (q11EdgeS001G037082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G037082P03AtanP6 = N3.frac (31203782444009524809009670241647856698894797146442710317572739828019141199787730388779935162830974225824493708216723038890558001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7d7559b8e5e4e613
  have hBridge2 : q11EdgeS001G037082P03AtanP5 = N3.frac (17586228069902169795558586052880948256785928684173064455971946401306385766834888262205007524171555379066249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3ea639a2f6b96425
  have hBridge3 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42122803693 : Int) * (42122803693 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774330590959014438249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P03AtanDown ^ 2) = (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanDown) := pow_two q11EdgeS001G037082P03AtanDown
  have hBridge10 : (q11EdgeS001G037082P03AtanDown ^ 2) = N3.frac (1774330590959014438249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17586228069902169795558586052880948256785928684173064455971946401306385766834888262205007524171555379066249 : Int) * (1774330590959014438249 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (31203782444009524809009670241647856698894797146442710317572739828019141199787730388779935162830974225824493708216723038890558001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P03AtanP5 * (q11EdgeS001G037082P03AtanDown ^ 2)) = N3.frac (31203782444009524809009670241647856698894797146442710317572739828019141199787730388779935162830974225824493708216723038890558001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31203782444009524809009670241647856698894797146442710317572739828019141199787730388779935162830974225824493708216723038890558001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (31203782444009524809009670241647856698894797146442710317572739828019141199787730388779935162830974225824493708216723038890558001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P03AtanP5 * (q11EdgeS001G037082P03AtanDown ^ 2)) = q11EdgeS001G037082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P03AtanDown ^ 2) 5 q11EdgeS001G037082P03AtanP5 q11EdgeS001G037082P03AtanP6 q11EdgeS001G037082P03AtanP5_exact hBridge19
def q11EdgeS001G037082P03AtanSeries : QI := ⟨((1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547 : Rat) / (45045 * 2 ^ 507)), ((1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G037082P03AtanShifted : QI := ⟨((1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547 : Rat) / (45045 * 2 ^ 507)), ((1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G037082P03AtanPositive : QI := ⟨((537934603500126030022599979028600387747111734355786298233139990194693688467322581708032894316493950751436312155163520420672263678831751729860631702865805029042447991507471 : Rat) / (859165191650390625 * 2 ^ 507)), ((537934603500453608262962801997412345567776663711602423985874268524954694620742610996708519391328906303830882379556471710524784427390848618030930681291884112852411169306097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G037082P03AtanValue : QI := ⟨((1643027502619 : Rat) / 1099511627776), ((1643027502621 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_216161aef9255426 : q11EdgeS001G037082P03AtanSeries.lo = N3.frac (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9db95d70013f82e6 : q11EdgeS001G037082P03AtanSeries.hi = N3.frac (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanSeries_exact : atser q11EdgeS001G037082P03AtanRatio = q11EdgeS001G037082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082P03AtanRatio q11EdgeS001G037082P03AtanDown q11EdgeS001G037082P03AtanUp q11EdgeS001G037082P03AtanH0 q11EdgeS001G037082P03AtanP6 q11EdgeS001G037082P03AtanSeries
    q11EdgeS001G037082P03AtanDown_exact q11EdgeS001G037082P03AtanUp_exact q11EdgeS001G037082P03AtanH0_exact q11EdgeS001G037082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P03AtanDown = N3.frac (42122803693) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G037082P03AtanUp = N3.frac (84245607387) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082P03AtanH0 = N3.frac (8720749698284796171634964346301834947526654723754022895532635067741388193064744304348646693772881038356644705696298016877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4a6d4320fc06118b
  have hBridge7 : q11EdgeS001G037082P03AtanP6 = N3.frac (31203782444009524809009670241647856698894797146442710317572739828019141199787730388779935162830974225824493708216723038890558001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7d7559b8e5e4e613
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (42122803693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42122803693 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42122803693 : Int) * (8720749698284796171634964346301834947526654723754022895532635067741388193064744304348646693772881038356644705696298016877 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (367342427596639447944297538014326264020352232813681850447548633633478251747774208371317890912008553505738948260192920241735071926761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanH0) = N3.frac (367342427596639447944297538014326264020352232813681850447548633633478251747774208371317890912008553505738948260192920241735071926761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42122803693 : Int) * (31203782444009524809009670241647856698894797146442710317572739828019141199787730388779935162830974225824493708216723038890558001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1314390802368092977352127657327596540561740550258662859977982208023812865805107060436587778641197117454347799542326645666937379187353497693 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanP6) = N3.frac (1314390802368092977352127657327596540561740550258662859977982208023812865805107060436587778641197117454347799542326645666937379187353497693) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1314390802368092977352127657327596540561740550258662859977982208023812865805107060436587778641197117454347799542326645666937379187353497693 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1314390802368092977352127657327596540561740550258662859977982208023812865805107060436587778641197117454347799542326645666937379187353497693 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanP6) / (13 : Rat)) = N3.frac (1314390802368092977352127657327596540561740550258662859977982208023812865805107060436587778641197117454347799542326645666937379187353497693) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((367342427596639447944297538014326264020352232813681850447548633633478251747774208371317890912008553505738948260192920241735071926761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1314390802368092977352127657327596540561740550258662859977982208023812865805107060436587778641197117454347799542326645666937379187353497693 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanH0) - ((q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanP6) / (13 : Rat))) = N3.frac (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((367342427596639447944297538014326264020352232813681850447548633633478251747774208371317890912008553505738948260192920241735071926761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1314390802368092977352127657327596540561740550258662859977982208023812865805107060436587778641197117454347799542326645666937379187353497693 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1443291672424863042290804024347026986552726378805934410727192951250391217644185427130513842973470754441782571509630601224253888364698833747221060434560228037 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanH0) + ((q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanP6) / (13 : Rat))) = N3.frac (1443291672424863042290804024347026986552726378805934410727192951250391217644185427130513842973470754441782571509630601224253888364698833747221060434560228037) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((84245607387 : Int) * 549755813888 - (42122803693 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G037082P03AtanUp - q11EdgeS001G037082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1443291672424863042290804024347026986552726378805934410727192951250391217644185427130513842973470754441782571509630601224253888364698833747221060434560228037 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanH0) + ((q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P03AtanUp - q11EdgeS001G037082P03AtanDown)) = N3.frac (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082P03AtanSeries.lo = N3.frac (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_216161aef9255426
  have hBridge52 : q11EdgeS001G037082P03AtanSeries.hi = N3.frac (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9db95d70013f82e6
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanH0) - ((q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanP6) / (13 : Rat))) = q11EdgeS001G037082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanH0) + ((q11EdgeS001G037082P03AtanDown * q11EdgeS001G037082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P03AtanUp - q11EdgeS001G037082P03AtanDown)) = q11EdgeS001G037082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b7bd2ab081cc68bc : q11EdgeS001G037082P03AtanShifted.lo = N3.frac (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6c845b3c2ce746c : q11EdgeS001G037082P03AtanShifted.hi = N3.frac (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanShifted_exact : atanS q11EdgeS001G037082P03AtanReduced = q11EdgeS001G037082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082P03AtanReduced q11EdgeS001G037082P03AtanRatio q11EdgeS001G037082P03AtanIndex q11EdgeS001G037082P03AtanSeries q11EdgeS001G037082P03AtanShifted
    q11EdgeS001G037082P03AtanIndex_exact q11EdgeS001G037082P03AtanRatio_exact q11EdgeS001G037082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P03AtanSeries.lo = N3.frac (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_216161aef9255426
  have hBridge5 : q11EdgeS001G037082P03AtanSeries.hi = N3.frac (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9db95d70013f82e6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082P03AtanSeries.lo) = N3.frac (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082P03AtanSeries.hi) = N3.frac (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082P03AtanShifted.lo = N3.frac (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7bd2ab081cc68bc
  have hBridge17 : q11EdgeS001G037082P03AtanShifted.hi = N3.frac (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6c845b3c2ce746c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082P03AtanSeries.lo) = q11EdgeS001G037082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082P03AtanSeries.hi) = q11EdgeS001G037082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5df276a42b78db03 : q11EdgeS001G037082P03AtanPositive.lo = N3.frac (537934603500126030022599979028600387747111734355786298233139990194693688467322581708032894316493950751436312155163520420672263678831751729860631702865805029042447991507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04fd95641d1252aa : q11EdgeS001G037082P03AtanPositive.hi = N3.frac (537934603500453608262962801997412345567776663711602423985874268524954694620742610996708519391328906303830882379556471710524784427390848618030930681291884112852411169306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G037082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P03AtanPositive_exact : atanP q11EdgeS001G037082P03AtanMagnitude = q11EdgeS001G037082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082P03AtanMagnitude q11EdgeS001G037082P03AtanReduced q11EdgeS001G037082P03AtanShifted q11EdgeS001G037082P03AtanPositive
    q11EdgeS001G037082P03AtanReduced_exact q11EdgeS001G037082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P03AtanMagnitude = N3.frac (11579781924812004653) (887253701562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (887253701562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 887253701562499999 rfl
  have hInt7 : (1 : Int) * 887253701562500000 < (11579781924812004653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10692528223249504652 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082P03AtanShifted.lo = N3.frac (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7bd2ab081cc68bc
  have hBridge24 : q11EdgeS001G037082P03AtanShifted.hi = N3.frac (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6c845b3c2ce746c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1443291672442028467516510063173026015753902303640217321290711460221393503440855943484900603515257764746042214556614781413751417823722937026575740709416409797 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (537934603500126030022599979028600387747111734355786298233139990194693688467322581708032894316493950751436312155163520420672263678831751729860631702865805029042447991507471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P03AtanShifted.hi) = N3.frac (537934603500126030022599979028600387747111734355786298233139990194693688467322581708032894316493950751436312155163520420672263678831751729860631702865805029042447991507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1443291672424853933562543613462693936308061098561908317865179658716771570227483822107353813581541928888476588013606642594003060041044361871183292074821215547 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (537934603500453608262962801997412345567776663711602423985874268524954694620742610996708519391328906303830882379556471710524784427390848618030930681291884112852411169306097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P03AtanShifted.lo) = N3.frac (537934603500453608262962801997412345567776663711602423985874268524954694620742610996708519391328906303830882379556471710524784427390848618030930681291884112852411169306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082P03AtanPositive.lo = N3.frac (537934603500126030022599979028600387747111734355786298233139990194693688467322581708032894316493950751436312155163520420672263678831751729860631702865805029042447991507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5df276a42b78db03
  have hBridge46 : q11EdgeS001G037082P03AtanPositive.hi = N3.frac (537934603500453608262962801997412345567776663711602423985874268524954694620742610996708519391328906303830882379556471710524784427390848618030930681291884112852411169306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04fd95641d1252aa
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (537934603500126030022599979028600387747111734355786298233139990194693688467322581708032894316493950751436312155163520420672263678831751729860631702865805029042447991507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (537934603500126030022599979028600387747111734355786298233139990194693688467322581708032894316493950751436312155163520420672263678831751729860631702865805029042447991507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P03AtanShifted.hi) = q11EdgeS001G037082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (537934603500453608262962801997412345567776663711602423985874268524954694620742610996708519391328906303830882379556471710524784427390848618030930681291884112852411169306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (537934603500453608262962801997412345567776663711602423985874268524954694620742610996708519391328906303830882379556471710524784427390848618030930681291884112852411169306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P03AtanShifted.lo) = q11EdgeS001G037082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082P03AtanValue_exact : atanI q11EdgeS001G037082P03AtanArgument = q11EdgeS001G037082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082P03AtanArgument q11EdgeS001G037082P03AtanMagnitude q11EdgeS001G037082P03AtanPositive q11EdgeS001G037082P03AtanValue
    q11EdgeS001G037082P03AtanMagnitude_exact q11EdgeS001G037082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P03AtanArgument = N3.frac (11579781924812004653) (887253701562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (887253701562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 887253701562499999 rfl
  have hInt7 : (0 : Int) * 887253701562500000 ≤ (11579781924812004653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11579781924812004653 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P03AtanPositive.lo = N3.frac (537934603500126030022599979028600387747111734355786298233139990194693688467322581708032894316493950751436312155163520420672263678831751729860631702865805029042447991507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5df276a42b78db03
  have hBridge10 : q11EdgeS001G037082P03AtanPositive.hi = N3.frac (537934603500453608262962801997412345567776663711602423985874268524954694620742610996708519391328906303830882379556471710524784427390848618030930681291884112852411169306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04fd95641d1252aa
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1643027502619 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (537934603500126030022599979028600387747111734355786298233139990194693688467322581708032894316493950751436312155163520420672263678831751729860631702865805029042447991507471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50965607416419201699538598913842270527530647624703983233335673031997703202685906708487563842134818043559776628768221915999605481155243990752989369560145742201263275114496 rfl
  have hInt13 : (537934603500126030022599979028600387747111734355786298233139990194693688467322581708032894316493950751436312155163520420672263678831751729860631702865805029042447991507471 : Int) * 1099511627776 < ((1643027502619 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 309019451012979505660676561959202660653130096916335698022218183598593963933663129728809558493852371309129897898883007084513556923897020486998923533915054257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G037082P03AtanPositive.lo) = N3.frac (1643027502619) 1099511627776 := root129_rdn_cert (1643027502619 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1643027502621 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (537934603500453608262962801997412345567776663711602423985874268524954694620742610996708519391328906303830882379556471710524784427390848618030930681291884112852411169306097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 51156633272345761612280062293547306036305422422443951675704011087814828699668799557254235464110790737105556267540872140513069120724647578849196395284287210190240871350271 rfl
  have hInt17 : (537934603500453608262962801997412345567776663711602423985874268524954694620742610996708519391328906303830882379556471710524784427390848618030930681291884112852411169306097 : Int) * 1099511627776 ≤ (1643027502621 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 308828425157052945747935098579497625144355322118595729579849845542776838436680236880042886871876398615584118260110356860000093284327616898902716508190912789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G037082P03AtanPositive.hi) = N3.frac (1643027502621) 1099511627776 := root129_rup_cert (1643027502621 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082P03AtanValue.lo = N3.frac (1643027502619) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G037082P03AtanValue.hi = N3.frac (1643027502621) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643027502619 : Int) * 1099511627776 = (1643027502619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082P03AtanPositive.lo) = q11EdgeS001G037082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643027502621 : Int) * 1099511627776 = (1643027502621 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082P03AtanPositive.hi) = q11EdgeS001G037082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082P03 : EV := ⟨⟨((-604609003593 : Rat) / 1099511627776), ((-604609003587 : Rat) / 1099511627776)⟩, ⟨((632492499747 : Rat) / 1099511627776), ((316246249875 : Rat) / 549755813888)⟩, ⟨((1643027502619 : Rat) / 1099511627776), ((1643027502621 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G037082P03AtU_exact : edge q11EdgeS001G037082P03U q11EdgeS001G037082Y = q11EdgeS001G037082P03 := by
  refine q11Edge082_exact q11EdgeS001G037082P03U q11EdgeS001G037082Y q11EdgeS001G037082P03LogArgument q11EdgeS001G037082P03AtanArgument q11EdgeS001G037082P03LogValue q11EdgeS001G037082P03AtanValue q11EdgeS001G037082P03
    q11EdgeS001G037082P03LogArgument_exact q11EdgeS001G037082P03AtanArgument_exact q11EdgeS001G037082P03LogValue_exact q11EdgeS001G037082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P03U = N3.frac (34739345774436013959) (19600423085092861250) := rfl
  have hBridge5 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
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
  have hInt17 : 0 < (19600423085092861250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19600423085092861249 rfl
  have hInt18 : (0 : Int) * 19600423085092861250 ≤ (34739345774436013959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34739345774436013959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082P03LogValue.lo = N3.frac (632492499747) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G037082P03LogValue.hi = N3.frac (316246249875) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (632492499747 : Int) * (1099511627776 : Int) = (632492499747 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.lo) = N3.frac (632492499747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (316246249875 : Int) * (549755813888 : Int) = (316246249875 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.hi) = N3.frac (316246249875) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082P03AtanValue.lo = N3.frac (1643027502619) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G037082P03AtanValue.hi = N3.frac (1643027502621) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((632492499747 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-467019128029 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.lo) - (1 : Rat)) = N3.frac (-467019128029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19600423085092861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21550893091388739633104814080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34739345774436013959 : Int) * (-467019128029 : Int) * (21550893091388739633104814080000 : Int) = (-16223938971875032958386652156811 : Int) * 19600423085092861250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.lo) - (1 : Rat))) = N3.frac (-16223938971875032958386652156811) (21550893091388739633104814080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (1643027502619 : Int) * (1077544654569436981655240704 : Int) = (218667335020154686971328125 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082P03AtanValue.lo) = N3.frac (218667335020154686971328125) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21550893091388739633104814080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21550893091388739633104814080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-16223938971875032958386652156811 : Int) * 1077544654569436981655240704 + (218667335020154686971328125 : Int) * 21550893091388739633104814080000) * (21550893091388739633104814080000 : Int) = (-11850592271471939218960089656811 : Int) * 21550893091388739633104814080000 * 1077544654569436981655240704 := rfl
  have hBridge57 : ((q11EdgeS001G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P03AtanValue.lo)) = N3.frac (-11850592271471939218960089656811) (21550893091388739633104814080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((316246249875 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-233509564013 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.hi) - (1 : Rat)) = N3.frac (-233509564013) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19600423085092861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10775446545694369816552407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34739345774436013959 : Int) * (-233509564013 : Int) * (10775446545694369816552407040000 : Int) = (-8111969485885407460531672057467 : Int) * 19600423085092861250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.hi) - (1 : Rat))) = N3.frac (-8111969485885407460531672057467) (10775446545694369816552407040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (1643027502621 : Int) * (1077544654569436981655240704 : Int) = (218667335020420863081796875 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082P03AtanValue.hi) = N3.frac (218667335020420863081796875) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10775446545694369816552407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10775446545694369816552407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8111969485885407460531672057467 : Int) * 1077544654569436981655240704 + (218667335020420863081796875 : Int) * 10775446545694369816552407040000) * (10775446545694369816552407040000 : Int) = (-5925296135681198829713703307467 : Int) * 10775446545694369816552407040000 * 1077544654569436981655240704 := rfl
  have hBridge77 : ((q11EdgeS001G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P03AtanValue.hi)) = N3.frac (-5925296135681198829713703307467) (10775446545694369816552407040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21550893091388739633104814080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-604609003593 : Int) * 21550893091388739633104814080000 ≤ (-11850592271471939218960089656811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8016180045467777301153174257664 rfl
  have hInt80 : (-11850592271471939218960089656811 : Int) * 1099511627776 < ((-604609003593 : Int)+1) * 21550893091388739633104814080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13534713045920962331951639822335 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P03AtanValue.lo))) = N3.frac (-604609003593) 1099511627776 := root129_rdn_cert (-604609003593 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10775446545694369816552407040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-604609003587 : Int)-1) * 10775446545694369816552407040000 < (-5925296135681198829713703307467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10351966509713010191240274116607 rfl
  have hInt84 : (-5925296135681198829713703307467 : Int) * 1099511627776 ≤ (-604609003587 : Int) * 10775446545694369816552407040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423480035981359625312132923392 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P03AtanValue.hi))) = N3.frac (-604609003587) 1099511627776 := root129_rup_cert (-604609003587 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082P03.g.lo = N3.frac (-604609003593) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-604609003593 : Int) * 1099511627776 = (-604609003593 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P03AtanValue.lo))) = q11EdgeS001G037082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082P03.g.hi = N3.frac (-604609003587) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-604609003587 : Int) * 1099511627776 = (-604609003587 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P03AtanValue.hi))) = q11EdgeS001G037082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082P03.l.lo = N3.frac (632492499747) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (632492499747 : Int) * 1099511627776 = (632492499747 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.lo) = q11EdgeS001G037082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082P03.l.hi = N3.frac (316246249875) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (316246249875 : Int) * 549755813888 = (316246249875 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P03LogValue.hi) = q11EdgeS001G037082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082P03.a.lo = N3.frac (1643027502619) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1643027502619 : Int) * 1099511627776 = (1643027502619 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G037082P03AtanValue.lo = q11EdgeS001G037082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082P03.a.hi = N3.frac (1643027502621) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1643027502621 : Int) * 1099511627776 = (1643027502621 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G037082P03AtanValue.hi = q11EdgeS001G037082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082P03_exact : edge (q11EdgeS001G037082X - pinnedEdge 3) q11EdgeS001G037082Y = q11EdgeS001G037082P03 := by
  rw [q11EdgeS001G037082P03U_exact]
  exact q11EdgeS001G037082P03AtU_exact

end Li2Lean.P0.Q11Data
end
