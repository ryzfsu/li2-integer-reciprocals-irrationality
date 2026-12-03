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
def q11EdgeS001G037082P06U : Rat := ((109556748470104763961 : Rat) / 78401692340371445000)
def q11EdgeS001G037082P06LogArgument : Rat := ((12116040690196638064099569254827524409521 : Rat) / 6146825361834258508822600571388025000000)
def q11EdgeS001G037082P06AtanArgument : Rat := ((36518916156701587987 : Rat) / 3549014806250000000)
theorem q11EdgeS001G037082P06U_exact : q11EdgeS001G037082X - pinnedEdge 6 = q11EdgeS001G037082P06U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 32 - (32 : Int) * 78401692340371445000) * (78401692340371445000 : Int) = (109556748470104763961 : Int) * 78401692340371445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G037082X - pinnedEdge 6) = N3.frac (109556748470104763961) (78401692340371445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082P06U = N3.frac (109556748470104763961) (78401692340371445000) := rfl
  have hInt9 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109556748470104763961 : Int) * 78401692340371445000 = (109556748470104763961 : Int) * 78401692340371445000 := rfl
  have hBridge12 : (q11EdgeS001G037082X - pinnedEdge 6) = q11EdgeS001G037082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082P06LogArgument_exact : q11EdgeS001G037082P06U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082P06LogArgument := by
  have hBridge1 : q11EdgeS001G037082P06U = N3.frac (109556748470104763961) (78401692340371445000) := rfl
  have hInt2 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109556748470104763961 : Int) * (109556748470104763961 : Int) * (6146825361834258508822600571388025000000 : Int) = (12002681135341802538748006754827524409521 : Int) * 78401692340371445000 * 78401692340371445000 := rfl
  have hBridge6 : (q11EdgeS001G037082P06U * q11EdgeS001G037082P06U) = N3.frac (12002681135341802538748006754827524409521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06U ^ 2) = (q11EdgeS001G037082P06U * q11EdgeS001G037082P06U) := pow_two q11EdgeS001G037082P06U
  have hBridge8 : (q11EdgeS001G037082P06U ^ 2) = N3.frac (12002681135341802538748006754827524409521) (6146825361834258508822600571388025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt10 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129408883750000 : Int) * (2129408883750000 : Int) * (245873014473370340352904022855521 : Int) = (4534382194193421014062500000000 : Int) * 15680338468074289 * 15680338468074289 := rfl
  have hBridge14 : (q11EdgeS001G037082Y * q11EdgeS001G037082Y) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G037082Y ^ 2) = (q11EdgeS001G037082Y * q11EdgeS001G037082Y) := pow_two q11EdgeS001G037082Y
  have hBridge16 : (q11EdgeS001G037082Y ^ 2) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := hBridge15.trans hBridge14
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((12002681135341802538748006754827524409521 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 6146825361834258508822600571388025000000) * (6146825361834258508822600571388025000000 : Int) = (12116040690196638064099569254827524409521 : Int) * 6146825361834258508822600571388025000000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082P06U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (12116040690196638064099569254827524409521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082P06LogArgument = N3.frac (12116040690196638064099569254827524409521) (6146825361834258508822600571388025000000) := rfl
  have hInt23 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12116040690196638064099569254827524409521 : Int) * 6146825361834258508822600571388025000000 = (12116040690196638064099569254827524409521 : Int) * 6146825361834258508822600571388025000000 := rfl
  have hBridge26 : ((q11EdgeS001G037082P06U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082P06AtanArgument_exact : q11EdgeS001G037082P06U / q11EdgeS001G037082Y = q11EdgeS001G037082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G037082P06U = N3.frac (109556748470104763961) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (109556748470104763961 : Int) * 15680338468074289 * (3549014806250000000 : Int) = (36518916156701587987 : Int) * 78401692340371445000 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082P06U / q11EdgeS001G037082Y) = N3.frac (36518916156701587987) (3549014806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082P06AtanArgument = N3.frac (36518916156701587987) (3549014806250000000) := rfl
  have hInt10 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36518916156701587987 : Int) * 3549014806250000000 = (36518916156701587987 : Int) * 3549014806250000000 := rfl
  have hBridge13 : (q11EdgeS001G037082P06U / q11EdgeS001G037082Y) = q11EdgeS001G037082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082P06LogK : Int := 1
def q11EdgeS001G037082P06LogDown : Rat := ((1083626655817 : Rat) / 1099511627776)
def q11EdgeS001G037082P06LogUp : Rat := ((541813327909 : Rat) / 549755813888)
def q11EdgeS001G037082P06LogY : Rat := ((-15884971959 : Rat) / 2183138283593)
theorem q11EdgeS001G037082P06LogK_exact : logRed q11EdgeS001G037082P06LogArgument = q11EdgeS001G037082P06LogK := by
  have hBridge1 : q11EdgeS001G037082P06LogArgument = N3.frac (12116040690196638064099569254827524409521) (6146825361834258508822600571388025000000) := rfl
  have hInt2 : (6146825361834258508822600571388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-381606542321406466159899465505179227119 : Int) * 12116040690196638064099569254827524409521 + (752186717898180417187609694967831129025 : Int) * 6146825361834258508822600571388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082P06LogArgument.num = (12116040690196638064099569254827524409521 : Int) ∧ q11EdgeS001G037082P06LogArgument.den = (6146825361834258508822600571388025000000 : Nat) := N3.canonical hInt2 (-381606542321406466159899465505179227119) (752186717898180417187609694967831129025) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12116040690196638064099569254827524409521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12116040690196638064099569254827524409521 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12116040690196638064099569254827524409521 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6146825361834258508822600571388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6146825361834258508822600571388025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6146825361834258508822600571388025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12293650723668517017645201142776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12116040690196638064099569254827524409521 : Int) * 1 * (12293650723668517017645201142776050000000 : Int) = (12116040690196638064099569254827524409521 : Int) * 6146825361834258508822600571388025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082P06LogArgument / pow2z (1 : Int)) = N3.frac (12116040690196638064099569254827524409521) (12293650723668517017645201142776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12293650723668517017645201142776050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12293650723668517017645201142776049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12116040690196638064099569254827524409521 : Int) * 3 ≤ (4 : Int) * 12293650723668517017645201142776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12826480824084153878282096806621626771437 rfl
  have hBridge42 : (q11EdgeS001G037082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12293650723668517017645201142776050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12293650723668517017645201142776049999999 rfl
  have hInt45 : (2 : Int) * 12293650723668517017645201142776050000000 ≤ (12116040690196638064099569254827524409521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11760820623252880157008305478930473228563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G037082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G037082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12116040690196638064099569254827524409521 : Int) - (Nat.log2 6146825361834258508822600571388025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G037082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G037082P06LogDown_exact : rdn (q11EdgeS001G037082P06LogArgument / pow2z q11EdgeS001G037082P06LogK) = q11EdgeS001G037082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G037082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P06LogArgument = N3.frac (12116040690196638064099569254827524409521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12293650723668517017645201142776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12116040690196638064099569254827524409521 : Int) * 1 * (12293650723668517017645201142776050000000 : Int) = (12116040690196638064099569254827524409521 : Int) * 6146825361834258508822600571388025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P06LogArgument / pow2z q11EdgeS001G037082P06LogK) = N3.frac (12116040690196638064099569254827524409521) (12293650723668517017645201142776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12293650723668517017645201142776050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1083626655817 : Int) * 12293650723668517017645201142776050000000 ≤ (12116040690196638064099569254827524409521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7198977502215124551136900380025092455296 rfl
  have hInt18 : (12116040690196638064099569254827524409521 : Int) * 1099511627776 < ((1083626655817 : Int)+1) * 12293650723668517017645201142776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5094673221453392466508300762750957544703 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082P06LogArgument / pow2z q11EdgeS001G037082P06LogK)) = N3.frac (1083626655817) 1099511627776 := root129_rdn_cert (1083626655817 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P06LogDown = N3.frac (1083626655817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083626655817 : Int) * 1099511627776 = (1083626655817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082P06LogArgument / pow2z q11EdgeS001G037082P06LogK)) = q11EdgeS001G037082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P06LogUp_exact : rup (q11EdgeS001G037082P06LogArgument / pow2z q11EdgeS001G037082P06LogK) = q11EdgeS001G037082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G037082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P06LogArgument = N3.frac (12116040690196638064099569254827524409521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12293650723668517017645201142776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12116040690196638064099569254827524409521 : Int) * 1 * (12293650723668517017645201142776050000000 : Int) = (12116040690196638064099569254827524409521 : Int) * 6146825361834258508822600571388025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P06LogArgument / pow2z q11EdgeS001G037082P06LogK) = N3.frac (12116040690196638064099569254827524409521) (12293650723668517017645201142776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12293650723668517017645201142776050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1083626655818 : Int)-1) * 12293650723668517017645201142776050000000 < (12116040690196638064099569254827524409521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7198977502215124551136900380025092455295 rfl
  have hInt18 : (12116040690196638064099569254827524409521 : Int) * 1099511627776 ≤ (1083626655818 : Int) * 12293650723668517017645201142776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5094673221453392466508300762750957544704 rfl
  have hBridge19 : (rup (q11EdgeS001G037082P06LogArgument / pow2z q11EdgeS001G037082P06LogK)) = N3.frac (1083626655818) 1099511627776 := root129_rup_cert (1083626655818 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P06LogUp = N3.frac (541813327909) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083626655818 : Int) * 549755813888 = (541813327909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082P06LogArgument / pow2z q11EdgeS001G037082P06LogK)) = q11EdgeS001G037082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P06LogY_exact : logCoordinate q11EdgeS001G037082P06LogDown = q11EdgeS001G037082P06LogY := by
  have hBridge1 : q11EdgeS001G037082P06LogDown = N3.frac (1083626655817) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1083626655817 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-15884971959 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082P06LogDown - (1 : Rat)) = N3.frac (-15884971959) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1083626655817 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2183138283593 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082P06LogDown + (1 : Rat)) = N3.frac (2183138283593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-15884971959 : Int) * 1099511627776 * (2183138283593 : Int) = (-15884971959 : Int) * 1099511627776 * (2183138283593 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082P06LogDown - (1 : Rat)) / (q11EdgeS001G037082P06LogDown + (1 : Rat))) = N3.frac (-15884971959) (2183138283593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082P06LogDown = ((q11EdgeS001G037082P06LogDown - (1 : Rat)) / (q11EdgeS001G037082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082P06LogDown = N3.frac (-15884971959) (2183138283593) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt23 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-15884971959 : Int) * 2183138283593 = (-15884971959 : Int) * 2183138283593 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082P06LogDown = q11EdgeS001G037082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082P06LogH0 : Rat := ((946849270962321637702199574800537085590187588719531710540034327247466797716057228043065355372241998069268315089161867962595788 : Rat) / 946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865)
def q11EdgeS001G037082P06LogH1 : Rat := ((198666430924427732211197969883428977727506017517696307556168551822343043545058582489066423960382996449 : Rat) / 595980360182994472556683104884148082465869582935997971244644827488741198698400985673397937953547993155)
def q11EdgeS001G037082P06LogH2 : Rat := ((8336708612378210324612248905836929821578256138188389484151735592975113662048 : Rat) / 41681966727086103892010894401462914258270184337609516022316518200405294682865)
def q11EdgeS001G037082P06LogH3 : Rat := ((249882332413932457708168406919161764214631846553495 : Rat) / 1749104299045477626714387561289463632537701228026477)
def q11EdgeS001G037082P06LogH4 : Rat := ((52429291409190534969565268 : Rat) / 471843183763649619205975251)
def q11EdgeS001G037082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P06LogP1 : Rat := ((252332334138216297681 : Rat) / 4766092765289390092989649)
def q11EdgeS001G037082P06LogP2 : Rat := ((63671606851640438000474779852642805977761 : Rat) / 22715640247343865282005033263499527695294821143201)
def q11EdgeS001G037082P06LogP3 : Rat := ((16066405175205277215876028290204381892123404609759340641872241 : Rat) / 108264848641782088031197128315488088982519959318466275382640307014039726449)
def q11EdgeS001G037082P06LogP4 : Rat := ((4054073519069865569358751629068949045217701205139268123194385365267789275226573121 : Rat) / 516000311846748461088037320246015655814605699511686555190168681808433938267013840409868344548526401)
def q11EdgeS001G037082P06LogP5 : Rat := ((1022973833834831720514952451660411926952791637315034839797480324891373151111772255189089683213649232401 : Rat) / 2459305353179857007394597119748471545227465384984191549726316196694451189136327972486386445968755969302160315963923496223249)
def q11EdgeS001G037082P06LogP6 : Rat := ((258129375253862914471962564895729979599691679278174110594516540693253170023894813471222321227312648067516484961853766362081 : Rat) / 11721277451427984831524601227908888299814993892955808469474939857072882130165895771590623778503337925331219559734204502262594427479873604762750149601)
theorem q11EdgeS001G037082P06LogH6_exact : hsum (q11EdgeS001G037082P06LogY ^ 2) 6 0 = q11EdgeS001G037082P06LogH6 := by
  have hBridge1 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt2 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge6 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge8 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082P06LogH5_exact : hsum (q11EdgeS001G037082P06LogY ^ 2) 5 1 = q11EdgeS001G037082P06LogH5 := by
  have hBridge1 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt2 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge6 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge8 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (252332334138216297681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4766092765289390092989649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH6)) = q11EdgeS001G037082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P06LogY ^ 2) 5 0 q11EdgeS001G037082P06LogH6 q11EdgeS001G037082P06LogH5 q11EdgeS001G037082P06LogH6_exact hBridge32
theorem q11EdgeS001G037082P06LogH4_exact : hsum (q11EdgeS001G037082P06LogY ^ 2) 4 2 = q11EdgeS001G037082P06LogH4 := by
  have hBridge1 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt2 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge6 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge8 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P06LogH4 = N3.frac (52429291409190534969565268) (471843183763649619205975251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52427020418183291022886139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (252332334138216297681 : Int) * (1 : Int) * (52427020418183291022886139 : Int) = (252332334138216297681 : Int) * 4766092765289390092989649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH5) = N3.frac (252332334138216297681) (52427020418183291022886139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52427020418183291022886139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (471843183763649619205975251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52427020418183291022886139 + (252332334138216297681 : Int) * 9) * (471843183763649619205975251 : Int) = (52429291409190534969565268 : Int) * 9 * 52427020418183291022886139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH5)) = N3.frac (52429291409190534969565268) (471843183763649619205975251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (471843183763649619205975251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471843183763649619205975251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52429291409190534969565268 : Int) * 471843183763649619205975251 = (52429291409190534969565268 : Int) * 471843183763649619205975251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH5)) = q11EdgeS001G037082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P06LogY ^ 2) 4 1 q11EdgeS001G037082P06LogH5 q11EdgeS001G037082P06LogH4 q11EdgeS001G037082P06LogH5_exact hBridge32
theorem q11EdgeS001G037082P06LogH3_exact : hsum (q11EdgeS001G037082P06LogY ^ 2) 3 3 = q11EdgeS001G037082P06LogH3 := by
  have hBridge1 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt2 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge6 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge8 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P06LogH3 = N3.frac (249882332413932457708168406919161764214631846553495) (1749104299045477626714387561289463632537701228026477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P06LogH4 = N3.frac (52429291409190534969565268) (471843183763649619205975251) := rfl
  have hInt19 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471843183763649619205975251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249872042720782518102055365898494804648243032575211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (252332334138216297681 : Int) * (52429291409190534969565268 : Int) * (249872042720782518102055365898494804648243032575211 : Int) = (1469956164277086587577288666708509484116282612 : Int) * 4766092765289390092989649 * 471843183763649619205975251 := rfl
  have hBridge23 : ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH4) = N3.frac (1469956164277086587577288666708509484116282612) (249872042720782518102055365898494804648243032575211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249872042720782518102055365898494804648243032575211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1749104299045477626714387561289463632537701228026477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249872042720782518102055365898494804648243032575211 + (1469956164277086587577288666708509484116282612 : Int) * 7) * (1749104299045477626714387561289463632537701228026477 : Int) = (249882332413932457708168406919161764214631846553495 : Int) * 7 * 249872042720782518102055365898494804648243032575211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH4)) = N3.frac (249882332413932457708168406919161764214631846553495) (1749104299045477626714387561289463632537701228026477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1749104299045477626714387561289463632537701228026477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1749104299045477626714387561289463632537701228026477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249882332413932457708168406919161764214631846553495 : Int) * 1749104299045477626714387561289463632537701228026477 = (249882332413932457708168406919161764214631846553495 : Int) * 1749104299045477626714387561289463632537701228026477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH4)) = q11EdgeS001G037082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P06LogY ^ 2) 3 2 q11EdgeS001G037082P06LogH4 q11EdgeS001G037082P06LogH3 q11EdgeS001G037082P06LogH4_exact hBridge32
theorem q11EdgeS001G037082P06LogH2_exact : hsum (q11EdgeS001G037082P06LogY ^ 2) 2 4 = q11EdgeS001G037082P06LogH2 := by
  have hBridge1 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt2 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge6 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge8 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P06LogH2 = N3.frac (8336708612378210324612248905836929821578256138188389484151735592975113662048) (41681966727086103892010894401462914258270184337609516022316518200405294682865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P06LogH3 = N3.frac (249882332413932457708168406919161764214631846553495) (1749104299045477626714387561289463632537701228026477) := rfl
  have hInt19 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1749104299045477626714387561289463632537701228026477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8336393345417220778402178880292582851654036867521903204463303640081058936573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (252332334138216297681 : Int) * (249882332413932457708168406919161764214631846553495 : Int) * (8336393345417220778402178880292582851654036867521903204463303640081058936573 : Int) = (63053392197909242014005108869393984843854133297255937686390578810945095 : Int) * 4766092765289390092989649 * 1749104299045477626714387561289463632537701228026477 := rfl
  have hBridge23 : ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH3) = N3.frac (63053392197909242014005108869393984843854133297255937686390578810945095) (8336393345417220778402178880292582851654036867521903204463303640081058936573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8336393345417220778402178880292582851654036867521903204463303640081058936573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41681966727086103892010894401462914258270184337609516022316518200405294682865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8336393345417220778402178880292582851654036867521903204463303640081058936573 + (63053392197909242014005108869393984843854133297255937686390578810945095 : Int) * 5) * (41681966727086103892010894401462914258270184337609516022316518200405294682865 : Int) = (8336708612378210324612248905836929821578256138188389484151735592975113662048 : Int) * 5 * 8336393345417220778402178880292582851654036867521903204463303640081058936573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH3)) = N3.frac (8336708612378210324612248905836929821578256138188389484151735592975113662048) (41681966727086103892010894401462914258270184337609516022316518200405294682865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41681966727086103892010894401462914258270184337609516022316518200405294682865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41681966727086103892010894401462914258270184337609516022316518200405294682865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8336708612378210324612248905836929821578256138188389484151735592975113662048 : Int) * 41681966727086103892010894401462914258270184337609516022316518200405294682865 = (8336708612378210324612248905836929821578256138188389484151735592975113662048 : Int) * 41681966727086103892010894401462914258270184337609516022316518200405294682865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH3)) = q11EdgeS001G037082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P06LogY ^ 2) 2 3 q11EdgeS001G037082P06LogH3 q11EdgeS001G037082P06LogH2 q11EdgeS001G037082P06LogH3_exact hBridge32
theorem q11EdgeS001G037082P06LogH1_exact : hsum (q11EdgeS001G037082P06LogY ^ 2) 1 5 = q11EdgeS001G037082P06LogH1 := by
  have hBridge1 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt2 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge6 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge8 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P06LogH1 = N3.frac (198666430924427732211197969883428977727506017517696307556168551822343043545058582489066423960382996449) (595980360182994472556683104884148082465869582935997971244644827488741198698400985673397937953547993155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P06LogH2 = N3.frac (8336708612378210324612248905836929821578256138188389484151735592975113662048) (41681966727086103892010894401462914258270184337609516022316518200405294682865) := rfl
  have hInt19 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41681966727086103892010894401462914258270184337609516022316518200405294682865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (198660120060998157518894368294716027488623194311999323748214942496247066232800328557799312651182664385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (252332334138216297681 : Int) * (8336708612378210324612248905836929821578256138188389484151735592975113662048 : Int) * (198660120060998157518894368294716027488623194311999323748214942496247066232800328557799312651182664385 : Int) = (2103621143191564101200529570983412960941068565661269317869775365325770752751310422370436400110688 : Int) * 4766092765289390092989649 * 41681966727086103892010894401462914258270184337609516022316518200405294682865 := rfl
  have hBridge23 : ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH2) = N3.frac (2103621143191564101200529570983412960941068565661269317869775365325770752751310422370436400110688) (198660120060998157518894368294716027488623194311999323748214942496247066232800328557799312651182664385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198660120060998157518894368294716027488623194311999323748214942496247066232800328557799312651182664385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (595980360182994472556683104884148082465869582935997971244644827488741198698400985673397937953547993155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 198660120060998157518894368294716027488623194311999323748214942496247066232800328557799312651182664385 + (2103621143191564101200529570983412960941068565661269317869775365325770752751310422370436400110688 : Int) * 3) * (595980360182994472556683104884148082465869582935997971244644827488741198698400985673397937953547993155 : Int) = (198666430924427732211197969883428977727506017517696307556168551822343043545058582489066423960382996449 : Int) * 3 * 198660120060998157518894368294716027488623194311999323748214942496247066232800328557799312651182664385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH2)) = N3.frac (198666430924427732211197969883428977727506017517696307556168551822343043545058582489066423960382996449) (595980360182994472556683104884148082465869582935997971244644827488741198698400985673397937953547993155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (595980360182994472556683104884148082465869582935997971244644827488741198698400985673397937953547993155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595980360182994472556683104884148082465869582935997971244644827488741198698400985673397937953547993155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198666430924427732211197969883428977727506017517696307556168551822343043545058582489066423960382996449 : Int) * 595980360182994472556683104884148082465869582935997971244644827488741198698400985673397937953547993155 = (198666430924427732211197969883428977727506017517696307556168551822343043545058582489066423960382996449 : Int) * 595980360182994472556683104884148082465869582935997971244644827488741198698400985673397937953547993155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH2)) = q11EdgeS001G037082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P06LogY ^ 2) 1 4 q11EdgeS001G037082P06LogH2 q11EdgeS001G037082P06LogH1 q11EdgeS001G037082P06LogH2_exact hBridge32
theorem q11EdgeS001G037082P06LogH0_exact : hsum (q11EdgeS001G037082P06LogY ^ 2) 0 6 = q11EdgeS001G037082P06LogH0 := by
  have hBridge1 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt2 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge6 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge8 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P06LogH0 = N3.frac (946849270962321637702199574800537085590187588719531710540034327247466797716057228043065355372241998069268315089161867962595788) (946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P06LogH1 = N3.frac (198666430924427732211197969883428977727506017517696307556168551822343043545058582489066423960382996449) (595980360182994472556683104884148082465869582935997971244644827488741198698400985673397937953547993155) := rfl
  have hInt19 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (595980360182994472556683104884148082465869582935997971244644827488741198698400985673397937953547993155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (252332334138216297681 : Int) * (198666430924427732211197969883428977727506017517696307556168551822343043545058582489066423960382996449 : Int) * (946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 : Int) = (16709988076689855279683697375540677613415500617963895402591520103089898570958635806573674270949887936593443051321916644923 : Int) * 4766092765289390092989649 * 595980360182994472556683104884148082465869582935997971244644827488741198698400985673397937953547993155 := rfl
  have hBridge23 : ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH1) = N3.frac (16709988076689855279683697375540677613415500617963895402591520103089898570958635806573674270949887936593443051321916644923) (946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 + (16709988076689855279683697375540677613415500617963895402591520103089898570958635806573674270949887936593443051321916644923 : Int) * 1) * (946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 : Int) = (946849270962321637702199574800537085590187588719531710540034327247466797716057228043065355372241998069268315089161867962595788 : Int) * 1 * 946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH1)) = N3.frac (946849270962321637702199574800537085590187588719531710540034327247466797716057228043065355372241998069268315089161867962595788) (946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (946849270962321637702199574800537085590187588719531710540034327247466797716057228043065355372241998069268315089161867962595788 : Int) * 946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 = (946849270962321637702199574800537085590187588719531710540034327247466797716057228043065355372241998069268315089161867962595788 : Int) * 946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P06LogY ^ 2) * q11EdgeS001G037082P06LogH1)) = q11EdgeS001G037082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P06LogY ^ 2) 0 5 q11EdgeS001G037082P06LogH1 q11EdgeS001G037082P06LogH0 q11EdgeS001G037082P06LogH1_exact hBridge32
theorem q11EdgeS001G037082P06LogP0_exact : (q11EdgeS001G037082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P06LogP0 := by
  have hBridge1 : q11EdgeS001G037082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082P06LogP1_exact : (q11EdgeS001G037082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P06LogP1 := by
  have hBridge1 : q11EdgeS001G037082P06LogP1 = N3.frac (252332334138216297681) (4766092765289390092989649) := rfl
  have hBridge2 : q11EdgeS001G037082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt4 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge8 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge10 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (252332334138216297681 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 1 * 4766092765289390092989649 := rfl
  have hBridge15 : (q11EdgeS001G037082P06LogP0 * (q11EdgeS001G037082P06LogY ^ 2)) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (252332334138216297681 : Int) * 4766092765289390092989649 = (252332334138216297681 : Int) * 4766092765289390092989649 := rfl
  have hBridge19 : (q11EdgeS001G037082P06LogP0 * (q11EdgeS001G037082P06LogY ^ 2)) = q11EdgeS001G037082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P06LogY ^ 2) 0 q11EdgeS001G037082P06LogP0 q11EdgeS001G037082P06LogP1 q11EdgeS001G037082P06LogP0_exact hBridge19
theorem q11EdgeS001G037082P06LogP2_exact : (q11EdgeS001G037082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P06LogP2 := by
  have hBridge1 : q11EdgeS001G037082P06LogP2 = N3.frac (63671606851640438000474779852642805977761) (22715640247343865282005033263499527695294821143201) := rfl
  have hBridge2 : q11EdgeS001G037082P06LogP1 = N3.frac (252332334138216297681) (4766092765289390092989649) := rfl
  have hBridge3 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt4 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge8 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge10 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge9.trans hBridge8
  have hInt11 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22715640247343865282005033263499527695294821143201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (252332334138216297681 : Int) * (252332334138216297681 : Int) * (22715640247343865282005033263499527695294821143201 : Int) = (63671606851640438000474779852642805977761 : Int) * 4766092765289390092989649 * 4766092765289390092989649 := rfl
  have hBridge15 : (q11EdgeS001G037082P06LogP1 * (q11EdgeS001G037082P06LogY ^ 2)) = N3.frac (63671606851640438000474779852642805977761) (22715640247343865282005033263499527695294821143201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22715640247343865282005033263499527695294821143201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22715640247343865282005033263499527695294821143201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63671606851640438000474779852642805977761 : Int) * 22715640247343865282005033263499527695294821143201 = (63671606851640438000474779852642805977761 : Int) * 22715640247343865282005033263499527695294821143201 := rfl
  have hBridge19 : (q11EdgeS001G037082P06LogP1 * (q11EdgeS001G037082P06LogY ^ 2)) = q11EdgeS001G037082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P06LogY ^ 2) 1 q11EdgeS001G037082P06LogP1 q11EdgeS001G037082P06LogP2 q11EdgeS001G037082P06LogP1_exact hBridge19
theorem q11EdgeS001G037082P06LogP3_exact : (q11EdgeS001G037082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P06LogP3 := by
  have hBridge1 : q11EdgeS001G037082P06LogP3 = N3.frac (16066405175205277215876028290204381892123404609759340641872241) (108264848641782088031197128315488088982519959318466275382640307014039726449) := rfl
  have hBridge2 : q11EdgeS001G037082P06LogP2 = N3.frac (63671606851640438000474779852642805977761) (22715640247343865282005033263499527695294821143201) := rfl
  have hBridge3 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt4 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge8 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge10 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge9.trans hBridge8
  have hInt11 : (22715640247343865282005033263499527695294821143201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108264848641782088031197128315488088982519959318466275382640307014039726449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63671606851640438000474779852642805977761 : Int) * (252332334138216297681 : Int) * (108264848641782088031197128315488088982519959318466275382640307014039726449 : Int) = (16066405175205277215876028290204381892123404609759340641872241 : Int) * 22715640247343865282005033263499527695294821143201 * 4766092765289390092989649 := rfl
  have hBridge15 : (q11EdgeS001G037082P06LogP2 * (q11EdgeS001G037082P06LogY ^ 2)) = N3.frac (16066405175205277215876028290204381892123404609759340641872241) (108264848641782088031197128315488088982519959318466275382640307014039726449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108264848641782088031197128315488088982519959318466275382640307014039726449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108264848641782088031197128315488088982519959318466275382640307014039726449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16066405175205277215876028290204381892123404609759340641872241 : Int) * 108264848641782088031197128315488088982519959318466275382640307014039726449 = (16066405175205277215876028290204381892123404609759340641872241 : Int) * 108264848641782088031197128315488088982519959318466275382640307014039726449 := rfl
  have hBridge19 : (q11EdgeS001G037082P06LogP2 * (q11EdgeS001G037082P06LogY ^ 2)) = q11EdgeS001G037082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P06LogY ^ 2) 2 q11EdgeS001G037082P06LogP2 q11EdgeS001G037082P06LogP3 q11EdgeS001G037082P06LogP2_exact hBridge19
theorem q11EdgeS001G037082P06LogP4_exact : (q11EdgeS001G037082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P06LogP4 := by
  have hBridge1 : q11EdgeS001G037082P06LogP4 = N3.frac (4054073519069865569358751629068949045217701205139268123194385365267789275226573121) (516000311846748461088037320246015655814605699511686555190168681808433938267013840409868344548526401) := rfl
  have hBridge2 : q11EdgeS001G037082P06LogP3 = N3.frac (16066405175205277215876028290204381892123404609759340641872241) (108264848641782088031197128315488088982519959318466275382640307014039726449) := rfl
  have hBridge3 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt4 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge8 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge10 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge9.trans hBridge8
  have hInt11 : (108264848641782088031197128315488088982519959318466275382640307014039726449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (516000311846748461088037320246015655814605699511686555190168681808433938267013840409868344548526401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16066405175205277215876028290204381892123404609759340641872241 : Int) * (252332334138216297681 : Int) * (516000311846748461088037320246015655814605699511686555190168681808433938267013840409868344548526401 : Int) = (4054073519069865569358751629068949045217701205139268123194385365267789275226573121 : Int) * 108264848641782088031197128315488088982519959318466275382640307014039726449 * 4766092765289390092989649 := rfl
  have hBridge15 : (q11EdgeS001G037082P06LogP3 * (q11EdgeS001G037082P06LogY ^ 2)) = N3.frac (4054073519069865569358751629068949045217701205139268123194385365267789275226573121) (516000311846748461088037320246015655814605699511686555190168681808433938267013840409868344548526401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (516000311846748461088037320246015655814605699511686555190168681808433938267013840409868344548526401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (516000311846748461088037320246015655814605699511686555190168681808433938267013840409868344548526401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4054073519069865569358751629068949045217701205139268123194385365267789275226573121 : Int) * 516000311846748461088037320246015655814605699511686555190168681808433938267013840409868344548526401 = (4054073519069865569358751629068949045217701205139268123194385365267789275226573121 : Int) * 516000311846748461088037320246015655814605699511686555190168681808433938267013840409868344548526401 := rfl
  have hBridge19 : (q11EdgeS001G037082P06LogP3 * (q11EdgeS001G037082P06LogY ^ 2)) = q11EdgeS001G037082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P06LogY ^ 2) 3 q11EdgeS001G037082P06LogP3 q11EdgeS001G037082P06LogP4 q11EdgeS001G037082P06LogP3_exact hBridge19
theorem q11EdgeS001G037082P06LogP5_exact : (q11EdgeS001G037082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P06LogP5 := by
  have hBridge1 : q11EdgeS001G037082P06LogP5 = N3.frac (1022973833834831720514952451660411926952791637315034839797480324891373151111772255189089683213649232401) (2459305353179857007394597119748471545227465384984191549726316196694451189136327972486386445968755969302160315963923496223249) := rfl
  have hBridge2 : q11EdgeS001G037082P06LogP4 = N3.frac (4054073519069865569358751629068949045217701205139268123194385365267789275226573121) (516000311846748461088037320246015655814605699511686555190168681808433938267013840409868344548526401) := rfl
  have hBridge3 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt4 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge8 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge10 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge9.trans hBridge8
  have hInt11 : (516000311846748461088037320246015655814605699511686555190168681808433938267013840409868344548526401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2459305353179857007394597119748471545227465384984191549726316196694451189136327972486386445968755969302160315963923496223249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4054073519069865569358751629068949045217701205139268123194385365267789275226573121 : Int) * (252332334138216297681 : Int) * (2459305353179857007394597119748471545227465384984191549726316196694451189136327972486386445968755969302160315963923496223249 : Int) = (1022973833834831720514952451660411926952791637315034839797480324891373151111772255189089683213649232401 : Int) * 516000311846748461088037320246015655814605699511686555190168681808433938267013840409868344548526401 * 4766092765289390092989649 := rfl
  have hBridge15 : (q11EdgeS001G037082P06LogP4 * (q11EdgeS001G037082P06LogY ^ 2)) = N3.frac (1022973833834831720514952451660411926952791637315034839797480324891373151111772255189089683213649232401) (2459305353179857007394597119748471545227465384984191549726316196694451189136327972486386445968755969302160315963923496223249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2459305353179857007394597119748471545227465384984191549726316196694451189136327972486386445968755969302160315963923496223249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2459305353179857007394597119748471545227465384984191549726316196694451189136327972486386445968755969302160315963923496223249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1022973833834831720514952451660411926952791637315034839797480324891373151111772255189089683213649232401 : Int) * 2459305353179857007394597119748471545227465384984191549726316196694451189136327972486386445968755969302160315963923496223249 = (1022973833834831720514952451660411926952791637315034839797480324891373151111772255189089683213649232401 : Int) * 2459305353179857007394597119748471545227465384984191549726316196694451189136327972486386445968755969302160315963923496223249 := rfl
  have hBridge19 : (q11EdgeS001G037082P06LogP4 * (q11EdgeS001G037082P06LogY ^ 2)) = q11EdgeS001G037082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P06LogY ^ 2) 4 q11EdgeS001G037082P06LogP4 q11EdgeS001G037082P06LogP5 q11EdgeS001G037082P06LogP4_exact hBridge19
theorem q11EdgeS001G037082P06LogP6_exact : (q11EdgeS001G037082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P06LogP6 := by
  have hBridge1 : q11EdgeS001G037082P06LogP6 = N3.frac (258129375253862914471962564895729979599691679278174110594516540693253170023894813471222321227312648067516484961853766362081) (11721277451427984831524601227908888299814993892955808469474939857072882130165895771590623778503337925331219559734204502262594427479873604762750149601) := rfl
  have hBridge2 : q11EdgeS001G037082P06LogP5 = N3.frac (1022973833834831720514952451660411926952791637315034839797480324891373151111772255189089683213649232401) (2459305353179857007394597119748471545227465384984191549726316196694451189136327972486386445968755969302160315963923496223249) := rfl
  have hBridge3 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hInt4 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge8 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge10 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge9.trans hBridge8
  have hInt11 : (2459305353179857007394597119748471545227465384984191549726316196694451189136327972486386445968755969302160315963923496223249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11721277451427984831524601227908888299814993892955808469474939857072882130165895771590623778503337925331219559734204502262594427479873604762750149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1022973833834831720514952451660411926952791637315034839797480324891373151111772255189089683213649232401 : Int) * (252332334138216297681 : Int) * (11721277451427984831524601227908888299814993892955808469474939857072882130165895771590623778503337925331219559734204502262594427479873604762750149601 : Int) = (258129375253862914471962564895729979599691679278174110594516540693253170023894813471222321227312648067516484961853766362081 : Int) * 2459305353179857007394597119748471545227465384984191549726316196694451189136327972486386445968755969302160315963923496223249 * 4766092765289390092989649 := rfl
  have hBridge15 : (q11EdgeS001G037082P06LogP5 * (q11EdgeS001G037082P06LogY ^ 2)) = N3.frac (258129375253862914471962564895729979599691679278174110594516540693253170023894813471222321227312648067516484961853766362081) (11721277451427984831524601227908888299814993892955808469474939857072882130165895771590623778503337925331219559734204502262594427479873604762750149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11721277451427984831524601227908888299814993892955808469474939857072882130165895771590623778503337925331219559734204502262594427479873604762750149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11721277451427984831524601227908888299814993892955808469474939857072882130165895771590623778503337925331219559734204502262594427479873604762750149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (258129375253862914471962564895729979599691679278174110594516540693253170023894813471222321227312648067516484961853766362081 : Int) * 11721277451427984831524601227908888299814993892955808469474939857072882130165895771590623778503337925331219559734204502262594427479873604762750149601 = (258129375253862914471962564895729979599691679278174110594516540693253170023894813471222321227312648067516484961853766362081 : Int) * 11721277451427984831524601227908888299814993892955808469474939857072882130165895771590623778503337925331219559734204502262594427479873604762750149601 := rfl
  have hBridge19 : (q11EdgeS001G037082P06LogP5 * (q11EdgeS001G037082P06LogY ^ 2)) = q11EdgeS001G037082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P06LogY ^ 2) 5 q11EdgeS001G037082P06LogP5 q11EdgeS001G037082P06LogP6 q11EdgeS001G037082P06LogP5_exact hBridge19
def q11EdgeS001G037082P06LogPositive : QI := ⟨((746122548057 : Rat) / 1099511627776), ((746122548059 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P06LogPositive_exact : logPos q11EdgeS001G037082P06LogArgument q11EdgeS001G037082P06LogK = q11EdgeS001G037082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082P06LogArgument q11EdgeS001G037082P06LogK q11EdgeS001G037082P06LogDown q11EdgeS001G037082P06LogUp q11EdgeS001G037082P06LogY q11EdgeS001G037082P06LogH0 q11EdgeS001G037082P06LogP6 q11EdgeS001G037082P06LogPositive
    q11EdgeS001G037082P06LogDown_exact q11EdgeS001G037082P06LogUp_exact q11EdgeS001G037082P06LogY_exact q11EdgeS001G037082P06LogH0_exact q11EdgeS001G037082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P06LogDown = N3.frac (1083626655817) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082P06LogUp = N3.frac (541813327909) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G037082P06LogY = N3.frac (-15884971959) (2183138283593) := rfl
  have hBridge7 : q11EdgeS001G037082P06LogH0 = N3.frac (946849270962321637702199574800537085590187588719531710540034327247466797716057228043065355372241998069268315089161867962595788) (946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865) := rfl
  have hBridge8 : q11EdgeS001G037082P06LogP6 = N3.frac (258129375253862914471962564895729979599691679278174110594516540693253170023894813471222321227312648067516484961853766362081) (11721277451427984831524601227908888299814993892955808469474939857072882130165895771590623778503337925331219559734204502262594427479873604762750149601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1083626655817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083626655816 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2183138283593 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183138283592 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-15884971959 : Int) * 1 < (0 : Int) * 2183138283593 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15884971958 rfl
  have hBridge16 : q11EdgeS001G037082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G037082P06LogY) = N3.frac (15884971959) (2183138283593) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-15884971959) (2183138283593))
  have hInt18 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-15884971959 : Int) * (946849270962321637702199574800537085590187588719531710540034327247466797716057228043065355372241998069268315089161867962595788 : Int) * (2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945 : Int) = (-15040674118636072160438397438328254622739712812359585937539750035223439735503094311503361614492434146292459324838512857397894553231508692 : Int) * 2183138283593 * 946832560974244947846919891103161544912574173218913746644631735727363707817486269407258781697971048181331721646110546045950865 := rfl
  have hBridge22 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogH0) = N3.frac (-15040674118636072160438397438328254622739712812359585937539750035223439735503094311503361614492434146292459324838512857397894553231508692) (2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15040674118636072160438397438328254622739712812359585937539750035223439735503094311503361614492434146292459324838512857397894553231508692 : Int) * (2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945 : Int) = (-30081348237272144320876794876656509245479425624719171875079500070446879471006188623006723228984868292584918649677025714795789106463017384 : Int) * 1 * 2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogH0)) = N3.frac (-30081348237272144320876794876656509245479425624719171875079500070446879471006188623006723228984868292584918649677025714795789106463017384) (2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11721277451427984831524601227908888299814993892955808469474939857072882130165895771590623778503337925331219559734204502262594427479873604762750149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25589169536827824231941457202050790611446865746913320875449172533496996634755975303135690767253989368728860265655560352362813283375497774054336031582231113796393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15884971959 : Int) * (258129375253862914471962564895729979599691679278174110594516540693253170023894813471222321227312648067516484961853766362081 : Int) * (25589169536827824231941457202050790611446865746913320875449172533496996634755975303135690767253989368728860265655560352362813283375497774054336031582231113796393 : Int) = (4100377887701800902817140635066388484776744370379417107513660068074009026317428471955902026150751879478534902389292263320194125886679 : Int) * 2183138283593 * 11721277451427984831524601227908888299814993892955808469474939857072882130165895771590623778503337925331219559734204502262594427479873604762750149601 := rfl
  have hBridge32 : ((-q11EdgeS001G037082P06LogY) * q11EdgeS001G037082P06LogP6) = N3.frac (4100377887701800902817140635066388484776744370379417107513660068074009026317428471955902026150751879478534902389292263320194125886679) (25589169536827824231941457202050790611446865746913320875449172533496996634755975303135690767253989368728860265655560352362813283375497774054336031582231113796393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2183138283593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-15884971959 : Int) * (-15884971959 : Int) * (4766092765289390092989649 : Int) = (252332334138216297681 : Int) * 2183138283593 * 2183138283593 := rfl
  have hBridge37 : (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) = N3.frac (252332334138216297681) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G037082P06LogY ^ 2) = (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogY) := pow_two q11EdgeS001G037082P06LogY
  have hBridge39 : (q11EdgeS001G037082P06LogY ^ 2) = N3.frac (252332334138216297681) (4766092765289390092989649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4766092765289390092989649 - (252332334138216297681 : Int) * 1) * (4766092765289390092989649 : Int) = (4765840432955251876691968 : Int) * 1 * 4766092765289390092989649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G037082P06LogY ^ 2)) = N3.frac (4765840432955251876691968) (4766092765289390092989649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25589169536827824231941457202050790611446865746913320875449172533496996634755975303135690767253989368728860265655560352362813283375497774054336031582231113796393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4766092765289390092989649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25587814763600389107487174369993067150587103493402529742411634015599191324302506488096751330309337178313147194766502038873622071476249768985167153271519603326976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4765840432955251876691968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4100377887701800902817140635066388484776744370379417107513660068074009026317428471955902026150751879478534902389292263320194125886679 : Int) * 4766092765289390092989649 * (25587814763600389107487174369993067150587103493402529742411634015599191324302506488096751330309337178313147194766502038873622071476249768985167153271519603326976 : Int) = (4100377887701800902817140635066388484776744370379417107513660068074009026317428471955902026150751879478534902389292263320194125886679 : Int) * 25589169536827824231941457202050790611446865746913320875449172533496996634755975303135690767253989368728860265655560352362813283375497774054336031582231113796393 * (4765840432955251876691968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G037082P06LogY) * q11EdgeS001G037082P06LogP6) / ((1 : Rat) - (q11EdgeS001G037082P06LogY ^ 2))) = N3.frac (4100377887701800902817140635066388484776744370379417107513660068074009026317428471955902026150751879478534902389292263320194125886679) (25587814763600389107487174369993067150587103493402529742411634015599191324302506488096751330309337178313147194766502038873622071476249768985167153271519603326976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25587814763600389107487174369993067150587103493402529742411634015599191324302506488096751330309337178313147194766502038873622071476249768985167153271519603326976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12793907381800194553743587184996533575293551746701264871205817007799595662151253244048375665154668589156573597383251019436811035738124884492583576635759801663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4100377887701800902817140635066388484776744370379417107513660068074009026317428471955902026150751879478534902389292263320194125886679 : Int) * (12793907381800194553743587184996533575293551746701264871205817007799595662151253244048375665154668589156573597383251019436811035738124884492583576635759801663488 : Int) = (4100377887701800902817140635066388484776744370379417107513660068074009026317428471955902026150751879478534902389292263320194125886679 : Int) * 1 * 25587814763600389107487174369993067150587103493402529742411634015599191324302506488096751330309337178313147194766502038873622071476249768985167153271519603326976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G037082P06LogY) * q11EdgeS001G037082P06LogP6) / ((1 : Rat) - (q11EdgeS001G037082P06LogY ^ 2)))) = N3.frac (4100377887701800902817140635066388484776744370379417107513660068074009026317428471955902026150751879478534902389292263320194125886679) (12793907381800194553743587184996533575293551746701264871205817007799595662151253244048375665154668589156573597383251019436811035738124884492583576635759801663488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G037082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G037082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G037082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G037082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((541813327909 : Int) * 1099511627776 - (1083626655817 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G037082P06LogUp - q11EdgeS001G037082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083626655817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1083626655817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1083626655817 : Int) = (1 : Int) * 1099511627776 * (1083626655817 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G037082P06LogUp - q11EdgeS001G037082P06LogDown) / q11EdgeS001G037082P06LogDown) = N3.frac (1) (1083626655817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12793907381800194553743587184996533575293551746701264871205817007799595662151253244048375665154668589156573597383251019436811035738124884492583576635759801663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30081348237272144320876794876656509245479425624719171875079500070446879471006188623006723228984868292584918649677025714795789106463017384 : Int) * 12793907381800194553743587184996533575293551746701264871205817007799595662151253244048375665154668589156573597383251019436811035738124884492583576635759801663488 - (4100377887701800902817140635066388484776744370379417107513660068074009026317428471955902026150751879478534902389292263320194125886679 : Int) * 2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945) * (4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880 : Int) = (-71681452853499389574426326616570026850348074048593797102960818012848778849397381762516817486523434671800611885762517400625593070868553115903043160828545264957271 : Int) * 2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945 * 12793907381800194553743587184996533575293551746701264871205817007799595662151253244048375665154668589156573597383251019436811035738124884492583576635759801663488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P06LogY) * q11EdgeS001G037082P06LogP6) / ((1 : Rat) - (q11EdgeS001G037082P06LogY ^ 2))))) = N3.frac (-71681452853499389574426326616570026850348074048593797102960818012848778849397381762516817486523434671800611885762517400625593070868553115903043160828545264957271) (4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G037082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (469747003745372286147239786741606276177217237709044168034957842636379654877494096656668151005224934275177081584220089195553994060437973072971790028073074688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-71681452853499389574426326616570026850348074048593797102960818012848778849397381762516817486523434671800611885762517400625593070868553115903043160828545264957271 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880) * (469747003745372286147239786741606276177217237709044168034957842636379654877494096656668151005224934275177081584220089195553994060437973072971790028073074688000000000000000000000 : Int) = (318767735167680082674969197098012553229002238378238293134268929955315946185451266288066383577496828201184265670734103145482816596165245014972566197186750622606336692054658002521 : Int) * 4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P06LogY) * q11EdgeS001G037082P06LogP6) / ((1 : Rat) - (q11EdgeS001G037082P06LogY ^ 2))))) + ((q11EdgeS001G037082P06LogK : Rat) * L2.lo)) = N3.frac (318767735167680082674969197098012553229002238378238293134268929955315946185451266288066383577496828201184265670734103145482816596165245014972566197186750622606336692054658002521) (469747003745372286147239786741606276177217237709044168034957842636379654877494096656668151005224934275177081584220089195553994060437973072971790028073074688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12793907381800194553743587184996533575293551746701264871205817007799595662151253244048375665154668589156573597383251019436811035738124884492583576635759801663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30081348237272144320876794876656509245479425624719171875079500070446879471006188623006723228984868292584918649677025714795789106463017384 : Int) * 12793907381800194553743587184996533575293551746701264871205817007799595662151253244048375665154668589156573597383251019436811035738124884492583576635759801663488 + (4100377887701800902817140635066388484776744370379417107513660068074009026317428471955902026150751879478534902389292263320194125886679 : Int) * 2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945) * (4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880 : Int) = (-71681452853499389574426323459279053319961378879395508101841684734755613657246208976998565069536484407380688479717957264546645872396678276148000404279068332214441 : Int) * 2067066412015277631321676491974726566456239361764440424693674190463413180487507330305607722171284796257199639019453422059093164323713657945 * 12793907381800194553743587184996533575293551746701264871205817007799595662151253244048375665154668589156573597383251019436811035738124884492583576635759801663488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P06LogY) * q11EdgeS001G037082P06LogP6) / ((1 : Rat) - (q11EdgeS001G037082P06LogY ^ 2))))) = N3.frac (-71681452853499389574426323459279053319961378879395508101841684734755613657246208976998565069536484407380688479717957264546645872396678276148000404279068332214441) (4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1083626655817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-71681452853499389574426323459279053319961378879395508101841684734755613657246208976998565069536484407380688479717957264546645872396678276148000404279068332214441 : Int) * 1083626655817 + (1 : Int) * 4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880) * (4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880 : Int) = (-71681452848953862463634295873288937076032568863921885740791478281098176746592956013297220137582382723089758656881889089631288199160664134611998295790207882053801 : Int) * 4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880 * 1083626655817 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P06LogY) * q11EdgeS001G037082P06LogP6) / ((1 : Rat) - (q11EdgeS001G037082P06LogY ^ 2))))) + ((q11EdgeS001G037082P06LogUp - q11EdgeS001G037082P06LogDown) / q11EdgeS001G037082P06LogDown)) = N3.frac (-71681452848953862463634295873288937076032568863921885740791478281098176746592956013297220137582382723089758656881889089631288199160664134611998295790207882053801) (4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G037082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (469747003745372286147239786741606276177217237709044168034957842636379654877494096656668151005224934275177081584220089195553994060437973072971790028073074688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-71681452848953862463634295873288937076032568863921885740791478281098176746592956013297220137582382723089758656881889089631288199160664134611998295790207882053801 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880) * (469747003745372286147239786741606276177217237709044168034957842636379654877494096656668151005224934275177081584220089195553994060437973072971790028073074688000000000000000000000 : Int) = (318767735168113577921448010754368808252720765814580110683846390926598007674386609581945171731991045544292393060638618957195042100725757617184920581971212165063260622890836545959 : Int) * 4925654341993074903191281066223665426488017422479986975414239548002844329928232498958624631084547406825280834992551642483172248759178080529644677004767523640442880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P06LogY) * q11EdgeS001G037082P06LogP6) / ((1 : Rat) - (q11EdgeS001G037082P06LogY ^ 2))))) + ((q11EdgeS001G037082P06LogUp - q11EdgeS001G037082P06LogDown) / q11EdgeS001G037082P06LogDown)) + ((q11EdgeS001G037082P06LogK : Rat) * L2.hi)) = N3.frac (318767735168113577921448010754368808252720765814580110683846390926598007674386609581945171731991045544292393060638618957195042100725757617184920581971212165063260622890836545959) (469747003745372286147239786741606276177217237709044168034957842636379654877494096656668151005224934275177081584220089195553994060437973072971790028073074688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (469747003745372286147239786741606276177217237709044168034957842636379654877494096656668151005224934275177081584220089195553994060437973072971790028073074688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (746122548057 : Int) * 469747003745372286147239786741606276177217237709044168034957842636379654877494096656668151005224934275177081584220089195553994060437973072971790028073074688000000000000000000000 ≤ (318767735167680082674969197098012553229002238378238293134268929955315946185451266288066383577496828201184265670734103145482816596165245014972566197186750622606336692054658002521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46515445319765070878997576893513320509264211077459904479940311904976185063617202941857937135655442040827000690732012989492059284289378426452320917044438717332266314849421623296 rfl
  have hInt115 : (318767735167680082674969197098012553229002238378238293134268929955315946185451266288066383577496828201184265670734103145482816596165245014972566197186750622606336692054658002521 : Int) * 1099511627776 < ((746122548057 : Int)+1) * 469747003745372286147239786741606276177217237709044168034957842636379654877494096656668151005224934275177081584220089195553994060437973072971790028073074688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423231558425607215268242209848092955667953026631584263555017530731403469813876893714810213869569492234350080893488076206061934776148594646519469111028635970667733685150578376703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P06LogY) * q11EdgeS001G037082P06LogP6) / ((1 : Rat) - (q11EdgeS001G037082P06LogY ^ 2))))) + ((q11EdgeS001G037082P06LogK : Rat) * L2.lo))) = N3.frac (746122548057) 1099511627776 := root129_rdn_cert (746122548057 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (469747003745372286147239786741606276177217237709044168034957842636379654877494096656668151005224934275177081584220089195553994060437973072971790028073074688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((746122548059 : Int)-1) * 469747003745372286147239786741606276177217237709044168034957842636379654877494096656668151005224934275177081584220089195553994060437973072971790028073074688000000000000000000000 < (318767735168113577921448010754368808252720765814580110683846390926598007674386609581945171731991045544292393060638618957195042100725757617184920581971212165063260622890836545959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53401505663471520329402040240042634313955006042733429980431886596818048456155006871393667030377549414734328455350913992850187975318753785214888347455529584827377401729524957183 rfl
  have hInt119 : (318767735168113577921448010754368808252720765814580110683846390926598007674386609581945171731991045544292393060638618957195042100725757617184920581971212165063260622890836545959 : Int) * 1099511627776 ≤ (746122548059 : Int) * 469747003745372286147239786741606276177217237709044168034957842636379654877494096656668151005224934275177081584220089195553994060437973072971790028073074688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 416345498081900765817837746501563641863262231666310738054525956039561606421339089785274483974847384860442753128869175202703806085119219287756901680617545103172622598270475042816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P06LogY) * q11EdgeS001G037082P06LogP6) / ((1 : Rat) - (q11EdgeS001G037082P06LogY ^ 2))))) + ((q11EdgeS001G037082P06LogUp - q11EdgeS001G037082P06LogDown) / q11EdgeS001G037082P06LogDown)) + ((q11EdgeS001G037082P06LogK : Rat) * L2.hi))) = N3.frac (746122548059) 1099511627776 := root129_rup_cert (746122548059 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G037082P06LogPositive.lo = N3.frac (746122548057) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G037082P06LogPositive.hi = N3.frac (746122548059) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (746122548057 : Int) * 1099511627776 = (746122548057 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P06LogY) * q11EdgeS001G037082P06LogP6) / ((1 : Rat) - (q11EdgeS001G037082P06LogY ^ 2))))) + ((q11EdgeS001G037082P06LogK : Rat) * L2.lo))) = q11EdgeS001G037082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (746122548059 : Int) * 1099511627776 = (746122548059 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G037082P06LogY * q11EdgeS001G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P06LogY) * q11EdgeS001G037082P06LogP6) / ((1 : Rat) - (q11EdgeS001G037082P06LogY ^ 2))))) + ((q11EdgeS001G037082P06LogUp - q11EdgeS001G037082P06LogDown) / q11EdgeS001G037082P06LogDown)) + ((q11EdgeS001G037082P06LogK : Rat) * L2.hi))) = q11EdgeS001G037082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G037082P06LogValue : QI := ⟨((746122548057 : Rat) / 1099511627776), ((746122548059 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P06LogValue_exact : logI q11EdgeS001G037082P06LogArgument = q11EdgeS001G037082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082P06LogArgument q11EdgeS001G037082P06LogK q11EdgeS001G037082P06LogPositive q11EdgeS001G037082P06LogValue q11EdgeS001G037082P06LogK_exact q11EdgeS001G037082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P06LogArgument = N3.frac (12116040690196638064099569254827524409521) (6146825361834258508822600571388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt7 : (0 : Int) * 6146825361834258508822600571388025000000 < (12116040690196638064099569254827524409521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12116040690196638064099569254827524409520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P06LogPositive.lo = N3.frac (746122548057) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G037082P06LogPositive.hi = N3.frac (746122548059) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G037082P06LogValue.lo = N3.frac (746122548057) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G037082P06LogValue.hi = N3.frac (746122548059) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (746122548057 : Int) * 1099511627776 = (746122548057 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G037082P06LogPositive.lo = q11EdgeS001G037082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746122548059 : Int) * 1099511627776 = (746122548059 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G037082P06LogPositive.hi = q11EdgeS001G037082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082P06AtanMagnitude : Rat := ((36518916156701587987 : Rat) / 3549014806250000000)
def q11EdgeS001G037082P06AtanReduced : Rat := ((3549014806250000000 : Rat) / 36518916156701587987)
def q11EdgeS001G037082P06AtanRatio : Rat := ((3549014806250000000 : Rat) / 36518916156701587987)
def q11EdgeS001G037082P06AtanDown : Rat := ((106853747517 : Rat) / 1099511627776)
def q11EdgeS001G037082P06AtanUp : Rat := ((53426873759 : Rat) / 549755813888)
def q11EdgeS001G037082P06AtanIndex : Nat := 0
theorem q11EdgeS001G037082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082P06AtanArgument = q11EdgeS001G037082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082P06AtanArgument = N3.frac (36518916156701587987) (3549014806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt5 : (0 : Int) * 3549014806250000000 ≤ (36518916156701587987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36518916156701587987 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082P06AtanMagnitude = N3.frac (36518916156701587987) (3549014806250000000) := rfl
  have hInt8 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36518916156701587987 : Int) * 3549014806250000000 = (36518916156701587987 : Int) * 3549014806250000000 := rfl
  have hBridge11 : q11EdgeS001G037082P06AtanArgument = q11EdgeS001G037082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082P06AtanMagnitude = q11EdgeS001G037082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G037082P06AtanMagnitude = N3.frac (36518916156701587987) (3549014806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt5 : (1 : Int) * 3549014806250000000 < (36518916156701587987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32969901350451587986 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36518916156701587987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36518916156701587987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3549014806250000000 * (36518916156701587987 : Int) = (3549014806250000000 : Int) * 1 * (36518916156701587987 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082P06AtanMagnitude) = N3.frac (3549014806250000000) (36518916156701587987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082P06AtanReduced = N3.frac (3549014806250000000) (36518916156701587987) := rfl
  have hInt14 : (36518916156701587987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (36518916156701587987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3549014806250000000 : Int) * 36518916156701587987 = (3549014806250000000 : Int) * 36518916156701587987 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082P06AtanMagnitude) = q11EdgeS001G037082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082P06AtanIndex_exact : atIdx q11EdgeS001G037082P06AtanReduced = q11EdgeS001G037082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G037082P06AtanReduced = N3.frac (3549014806250000000) (36518916156701587987) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (36518916156701587987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36518916156701587986 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3549014806250000000 : Int) * 8 < (1 : Int) * 36518916156701587987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8126797706701587986 rfl
  have hBridge13 : q11EdgeS001G037082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082P06AtanIndex]
theorem q11EdgeS001G037082P06AtanRatio_exact : (q11EdgeS001G037082P06AtanReduced - (q11EdgeS001G037082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082P06AtanReduced * ((q11EdgeS001G037082P06AtanIndex : Rat) / 4)) = q11EdgeS001G037082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G037082P06AtanReduced = N3.frac (3549014806250000000) (36518916156701587987) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (36518916156701587987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36518916156701587987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3549014806250000000 : Int) * 1 - (0 : Int) * 36518916156701587987) * (36518916156701587987 : Int) = (3549014806250000000 : Int) * 36518916156701587987 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082P06AtanReduced - ((q11EdgeS001G037082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (3549014806250000000) (36518916156701587987) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (36518916156701587987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3549014806250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 36518916156701587987 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082P06AtanReduced * ((q11EdgeS001G037082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082P06AtanReduced * ((q11EdgeS001G037082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36518916156701587987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36518916156701587987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3549014806250000000 : Int) * 1 * (36518916156701587987 : Int) = (3549014806250000000 : Int) * 36518916156701587987 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P06AtanReduced - ((q11EdgeS001G037082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P06AtanReduced * ((q11EdgeS001G037082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3549014806250000000) (36518916156701587987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082P06AtanRatio = N3.frac (3549014806250000000) (36518916156701587987) := rfl
  have hInt35 : (36518916156701587987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (36518916156701587987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3549014806250000000 : Int) * 36518916156701587987 = (3549014806250000000 : Int) * 36518916156701587987 := rfl
  have hBridge38 : ((q11EdgeS001G037082P06AtanReduced - ((q11EdgeS001G037082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P06AtanReduced * ((q11EdgeS001G037082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082P06AtanDown_exact : rdn q11EdgeS001G037082P06AtanRatio = q11EdgeS001G037082P06AtanDown := by
  have hBridge1 : q11EdgeS001G037082P06AtanRatio = N3.frac (3549014806250000000) (36518916156701587987) := rfl
  have hInt2 : 0 < (36518916156701587987 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (106853747517 : Int) * 36518916156701587987 ≤ (3549014806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18379268124141721721 rfl
  have hInt4 : (3549014806250000000 : Int) * 1099511627776 < ((106853747517 : Int)+1) * 36518916156701587987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18139648032559866265 rfl
  have hBridge5 : (rdn q11EdgeS001G037082P06AtanRatio) = N3.frac (106853747517) 1099511627776 := root129_rdn_cert (106853747517 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106853747517 : Int) * 1099511627776 = (106853747517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082P06AtanRatio) = q11EdgeS001G037082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082P06AtanUp_exact : rup q11EdgeS001G037082P06AtanRatio = q11EdgeS001G037082P06AtanUp := by
  have hBridge1 : q11EdgeS001G037082P06AtanRatio = N3.frac (3549014806250000000) (36518916156701587987) := rfl
  have hInt2 : 0 < (36518916156701587987 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((106853747518 : Int)-1) * 36518916156701587987 < (3549014806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18379268124141721720 rfl
  have hInt4 : (3549014806250000000 : Int) * 1099511627776 ≤ (106853747518 : Int) * 36518916156701587987 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18139648032559866266 rfl
  have hBridge5 : (rup q11EdgeS001G037082P06AtanRatio) = N3.frac (106853747518) 1099511627776 := root129_rup_cert (106853747518 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P06AtanUp = N3.frac (53426873759) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106853747518 : Int) * 549755813888 = (53426873759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082P06AtanRatio) = q11EdgeS001G037082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082P06AtanH0 : Rat := ((90095819333951848852874562103071821451412838256386768211319251257416653147411300958347500548357510506166427812039091120207 : Rat) / (35 * 2 ^ 400))
def q11EdgeS001G037082P06AtanH1 : Rat := ((74338742551808181077896344193935201647043820266351696095859125773566345356655528518869426695219131 : Rat) / (105 * 2 ^ 320))
def q11EdgeS001G037082P06AtanH2 : Rat := ((12285102502887907235791889634673370961137108176663562286512669935847081887 : Rat) / (35 * 2 ^ 240))
def q11EdgeS001G037082P06AtanH3 : Rat := ((1450848789389403569583565666006324307436405906181 : Rat) / (7 * 2 ^ 160))
def q11EdgeS001G037082P06AtanH4 : Rat := ((1199584045957734533525485 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G037082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P06AtanP1 : Rat := ((11417723358426783665289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G037082P06AtanP2 : Rat := ((130364406689564591812148282537881513183453521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G037082P06AtanP3 : Rat := ((1488464731366890494093499200973455075489785633014671386359552532569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G037082P06AtanP4 : Rat := ((16994878531522193295945675154996870147842422706396140344070600038523527914969740367297441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G037082P06AtanP5 : Rat := ((194042821582986822241334321495580073449990650463148164085382470740971080769941658298301385164806780981250225449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G037082P06AtanP6 : Rat := ((2215527256523109482329283388707509466235231458634879156539931761433167799719729933803917622227208930449832826468472764944781805739761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G037082P06AtanH6_exact : hsum (-q11EdgeS001G037082P06AtanDown ^ 2) 6 0 = q11EdgeS001G037082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge8 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (-11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082P06AtanH5_exact : hsum (-q11EdgeS001G037082P06AtanDown ^ 2) 5 1 = q11EdgeS001G037082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge8 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (-11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11417723358426783665289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH6)) = q11EdgeS001G037082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P06AtanDown ^ 2) 5 0 q11EdgeS001G037082P06AtanH6 q11EdgeS001G037082P06AtanH5 q11EdgeS001G037082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_70185c6ee0b86b25 : q11EdgeS001G037082P06AtanH4 = N3.frac (1199584045957734533525485) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanH4_exact : hsum (-q11EdgeS001G037082P06AtanDown ^ 2) 4 2 = q11EdgeS001G037082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge8 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (-11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P06AtanH4 = N3.frac (1199584045957734533525485) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70185c6ee0b86b25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-11417723358426783665289 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1037974850766071242299 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH5) = N3.frac (-1037974850766071242299) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1037974850766071242299 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1199584045957734533525485 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH5)) = N3.frac (1199584045957734533525485) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1199584045957734533525485 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1199584045957734533525485 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH5)) = q11EdgeS001G037082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P06AtanDown ^ 2) 4 1 q11EdgeS001G037082P06AtanH5 q11EdgeS001G037082P06AtanH4 q11EdgeS001G037082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f2fcaa00850144ad : q11EdgeS001G037082P06AtanH3 = N3.frac (1450848789389403569583565666006324307436405906181) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanH3_exact : hsum (-q11EdgeS001G037082P06AtanDown ^ 2) 3 3 = q11EdgeS001G037082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge8 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (-11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P06AtanH3 = N3.frac (1450848789389403569583565666006324307436405906181) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f2fcaa00850144ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P06AtanH4 = N3.frac (1199584045957734533525485) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70185c6ee0b86b25
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-11417723358426783665289 : Int) * (1199584045957734533525485 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1521835420214192660017023815708387459932376685 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH4) = N3.frac (-1521835420214192660017023815708387459932376685) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1521835420214192660017023815708387459932376685 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1450848789389403569583565666006324307436405906181 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH4)) = N3.frac (1450848789389403569583565666006324307436405906181) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1450848789389403569583565666006324307436405906181 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1450848789389403569583565666006324307436405906181 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH4)) = q11EdgeS001G037082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P06AtanDown ^ 2) 3 2 q11EdgeS001G037082P06AtanH4 q11EdgeS001G037082P06AtanH3 q11EdgeS001G037082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0108868ff6508a61 : q11EdgeS001G037082P06AtanH2 = N3.frac (12285102502887907235791889634673370961137108176663562286512669935847081887) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanH2_exact : hsum (-q11EdgeS001G037082P06AtanDown ^ 2) 2 4 = q11EdgeS001G037082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge8 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (-11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P06AtanH2 = N3.frac (12285102502887907235791889634673370961137108176663562286512669935847081887) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0108868ff6508a61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P06AtanH3 = N3.frac (1450848789389403569583565666006324307436405906181) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f2fcaa00850144ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-11417723358426783665289 : Int) * (1450848789389403569583565666006324307436405906181 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-16565390112156614258238574105411729931055820293154084067714694640251309 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH3) = N3.frac (-16565390112156614258238574105411729931055820293154084067714694640251309) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-16565390112156614258238574105411729931055820293154084067714694640251309 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12285102502887907235791889634673370961137108176663562286512669935847081887 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH3)) = N3.frac (12285102502887907235791889634673370961137108176663562286512669935847081887) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12285102502887907235791889634673370961137108176663562286512669935847081887 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12285102502887907235791889634673370961137108176663562286512669935847081887 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH3)) = q11EdgeS001G037082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P06AtanDown ^ 2) 2 3 q11EdgeS001G037082P06AtanH3 q11EdgeS001G037082P06AtanH2 q11EdgeS001G037082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_48b74e42c001a479 : q11EdgeS001G037082P06AtanH1 = N3.frac (74338742551808181077896344193935201647043820266351696095859125773566345356655528518869426695219131) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanH1_exact : hsum (-q11EdgeS001G037082P06AtanDown ^ 2) 1 5 = q11EdgeS001G037082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge8 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (-11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P06AtanH1 = N3.frac (74338742551808181077896344193935201647043820266351696095859125773566345356655528518869426695219131) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_48b74e42c001a479
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P06AtanH2 = N3.frac (12285102502887907235791889634673370961137108176663562286512669935847081887) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0108868ff6508a61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-11417723358426783665289 : Int) * (12285102502887907235791889634673370961137108176663562286512669935847081887 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-140267901807890601976471840666374121350279338710383617429110166737115015222296910644748782520343 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH2) = N3.frac (-140267901807890601976471840666374121350279338710383617429110166737115015222296910644748782520343) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-140267901807890601976471840666374121350279338710383617429110166737115015222296910644748782520343 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74338742551808181077896344193935201647043820266351696095859125773566345356655528518869426695219131 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH2)) = N3.frac (74338742551808181077896344193935201647043820266351696095859125773566345356655528518869426695219131) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74338742551808181077896344193935201647043820266351696095859125773566345356655528518869426695219131 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74338742551808181077896344193935201647043820266351696095859125773566345356655528518869426695219131 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH2)) = q11EdgeS001G037082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P06AtanDown ^ 2) 1 4 q11EdgeS001G037082P06AtanH2 q11EdgeS001G037082P06AtanH1 q11EdgeS001G037082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cc1acc0c0a57166a : q11EdgeS001G037082P06AtanH0 = N3.frac (90095819333951848852874562103071821451412838256386768211319251257416653147411300958347500548357510506166427812039091120207) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanH0_exact : hsum (-q11EdgeS001G037082P06AtanDown ^ 2) 0 6 = q11EdgeS001G037082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge8 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (-11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P06AtanH0 = N3.frac (90095819333951848852874562103071821451412838256386768211319251257416653147411300958347500548357510506166427812039091120207) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc1acc0c0a57166a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P06AtanH1 = N3.frac (74338742551808181077896344193935201647043820266351696095859125773566345356655528518869426695219131) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_48b74e42c001a479
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-11417723358426783665289 : Int) * (74338742551808181077896344193935201647043820266351696095859125773566345356655528518869426695219131 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-282926399089951785082608917033594150126864492636054737753826221506013623178140853690086816447313594090183207007071147953 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH1) = N3.frac (-282926399089951785082608917033594150126864492636054737753826221506013623178140853690086816447313594090183207007071147953) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-282926399089951785082608917033594150126864492636054737753826221506013623178140853690086816447313594090183207007071147953 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90095819333951848852874562103071821451412838256386768211319251257416653147411300958347500548357510506166427812039091120207 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH1)) = N3.frac (90095819333951848852874562103071821451412838256386768211319251257416653147411300958347500548357510506166427812039091120207) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90095819333951848852874562103071821451412838256386768211319251257416653147411300958347500548357510506166427812039091120207 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90095819333951848852874562103071821451412838256386768211319251257416653147411300958347500548357510506166427812039091120207 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P06AtanDown ^ 2)) * q11EdgeS001G037082P06AtanH1)) = q11EdgeS001G037082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P06AtanDown ^ 2) 0 5 q11EdgeS001G037082P06AtanH1 q11EdgeS001G037082P06AtanH0 q11EdgeS001G037082P06AtanH1_exact hBridge33
theorem q11EdgeS001G037082P06AtanP0_exact : (q11EdgeS001G037082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G037082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_75fb8b35d2a4af2f : q11EdgeS001G037082P06AtanP1 = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanP1_exact : (q11EdgeS001G037082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G037082P06AtanP1 = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_75fb8b35d2a4af2f
  have hBridge2 : q11EdgeS001G037082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge10 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11417723358426783665289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P06AtanP0 * (q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11417723358426783665289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11417723358426783665289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P06AtanP0 * (q11EdgeS001G037082P06AtanDown ^ 2)) = q11EdgeS001G037082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P06AtanDown ^ 2) 0 q11EdgeS001G037082P06AtanP0 q11EdgeS001G037082P06AtanP1 q11EdgeS001G037082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_acb68b1f629ab2c6 : q11EdgeS001G037082P06AtanP2 = N3.frac (130364406689564591812148282537881513183453521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanP2_exact : (q11EdgeS001G037082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G037082P06AtanP2 = N3.frac (130364406689564591812148282537881513183453521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acb68b1f629ab2c6
  have hBridge2 : q11EdgeS001G037082P06AtanP1 = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_75fb8b35d2a4af2f
  have hBridge3 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge10 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11417723358426783665289 : Int) * (11417723358426783665289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (130364406689564591812148282537881513183453521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P06AtanP1 * (q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (130364406689564591812148282537881513183453521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130364406689564591812148282537881513183453521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (130364406689564591812148282537881513183453521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P06AtanP1 * (q11EdgeS001G037082P06AtanDown ^ 2)) = q11EdgeS001G037082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P06AtanDown ^ 2) 1 q11EdgeS001G037082P06AtanP1 q11EdgeS001G037082P06AtanP2 q11EdgeS001G037082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_400dfd7f40f62284 : q11EdgeS001G037082P06AtanP3 = N3.frac (1488464731366890494093499200973455075489785633014671386359552532569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanP3_exact : (q11EdgeS001G037082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G037082P06AtanP3 = N3.frac (1488464731366890494093499200973455075489785633014671386359552532569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_400dfd7f40f62284
  have hBridge2 : q11EdgeS001G037082P06AtanP2 = N3.frac (130364406689564591812148282537881513183453521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acb68b1f629ab2c6
  have hBridge3 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge10 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130364406689564591812148282537881513183453521 : Int) * (11417723358426783665289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1488464731366890494093499200973455075489785633014671386359552532569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P06AtanP2 * (q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (1488464731366890494093499200973455075489785633014671386359552532569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1488464731366890494093499200973455075489785633014671386359552532569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1488464731366890494093499200973455075489785633014671386359552532569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P06AtanP2 * (q11EdgeS001G037082P06AtanDown ^ 2)) = q11EdgeS001G037082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P06AtanDown ^ 2) 2 q11EdgeS001G037082P06AtanP2 q11EdgeS001G037082P06AtanP3 q11EdgeS001G037082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_83c5da382665a6c3 : q11EdgeS001G037082P06AtanP4 = N3.frac (16994878531522193295945675154996870147842422706396140344070600038523527914969740367297441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanP4_exact : (q11EdgeS001G037082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G037082P06AtanP4 = N3.frac (16994878531522193295945675154996870147842422706396140344070600038523527914969740367297441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83c5da382665a6c3
  have hBridge2 : q11EdgeS001G037082P06AtanP3 = N3.frac (1488464731366890494093499200973455075489785633014671386359552532569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_400dfd7f40f62284
  have hBridge3 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge10 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1488464731366890494093499200973455075489785633014671386359552532569 : Int) * (11417723358426783665289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16994878531522193295945675154996870147842422706396140344070600038523527914969740367297441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P06AtanP3 * (q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (16994878531522193295945675154996870147842422706396140344070600038523527914969740367297441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16994878531522193295945675154996870147842422706396140344070600038523527914969740367297441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16994878531522193295945675154996870147842422706396140344070600038523527914969740367297441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P06AtanP3 * (q11EdgeS001G037082P06AtanDown ^ 2)) = q11EdgeS001G037082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P06AtanDown ^ 2) 3 q11EdgeS001G037082P06AtanP3 q11EdgeS001G037082P06AtanP4 q11EdgeS001G037082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_21873c43579977cc : q11EdgeS001G037082P06AtanP5 = N3.frac (194042821582986822241334321495580073449990650463148164085382470740971080769941658298301385164806780981250225449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanP5_exact : (q11EdgeS001G037082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G037082P06AtanP5 = N3.frac (194042821582986822241334321495580073449990650463148164085382470740971080769941658298301385164806780981250225449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21873c43579977cc
  have hBridge2 : q11EdgeS001G037082P06AtanP4 = N3.frac (16994878531522193295945675154996870147842422706396140344070600038523527914969740367297441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83c5da382665a6c3
  have hBridge3 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge10 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16994878531522193295945675154996870147842422706396140344070600038523527914969740367297441 : Int) * (11417723358426783665289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (194042821582986822241334321495580073449990650463148164085382470740971080769941658298301385164806780981250225449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P06AtanP4 * (q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (194042821582986822241334321495580073449990650463148164085382470740971080769941658298301385164806780981250225449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194042821582986822241334321495580073449990650463148164085382470740971080769941658298301385164806780981250225449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (194042821582986822241334321495580073449990650463148164085382470740971080769941658298301385164806780981250225449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P06AtanP4 * (q11EdgeS001G037082P06AtanDown ^ 2)) = q11EdgeS001G037082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P06AtanDown ^ 2) 4 q11EdgeS001G037082P06AtanP4 q11EdgeS001G037082P06AtanP5 q11EdgeS001G037082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4055e001e92116d3 : q11EdgeS001G037082P06AtanP6 = N3.frac (2215527256523109482329283388707509466235231458634879156539931761433167799719729933803917622227208930449832826468472764944781805739761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanP6_exact : (q11EdgeS001G037082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G037082P06AtanP6 = N3.frac (2215527256523109482329283388707509466235231458634879156539931761433167799719729933803917622227208930449832826468472764944781805739761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4055e001e92116d3
  have hBridge2 : q11EdgeS001G037082P06AtanP5 = N3.frac (194042821582986822241334321495580073449990650463148164085382470740971080769941658298301385164806780981250225449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21873c43579977cc
  have hBridge3 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106853747517 : Int) * (106853747517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11417723358426783665289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P06AtanDown ^ 2) = (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanDown) := pow_two q11EdgeS001G037082P06AtanDown
  have hBridge10 : (q11EdgeS001G037082P06AtanDown ^ 2) = N3.frac (11417723358426783665289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194042821582986822241334321495580073449990650463148164085382470740971080769941658298301385164806780981250225449 : Int) * (11417723358426783665289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2215527256523109482329283388707509466235231458634879156539931761433167799719729933803917622227208930449832826468472764944781805739761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P06AtanP5 * (q11EdgeS001G037082P06AtanDown ^ 2)) = N3.frac (2215527256523109482329283388707509466235231458634879156539931761433167799719729933803917622227208930449832826468472764944781805739761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2215527256523109482329283388707509466235231458634879156539931761433167799719729933803917622227208930449832826468472764944781805739761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2215527256523109482329283388707509466235231458634879156539931761433167799719729933803917622227208930449832826468472764944781805739761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P06AtanP5 * (q11EdgeS001G037082P06AtanDown ^ 2)) = q11EdgeS001G037082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P06AtanDown ^ 2) 5 q11EdgeS001G037082P06AtanP5 q11EdgeS001G037082P06AtanP6 q11EdgeS001G037082P06AtanP5_exact hBridge19
def q11EdgeS001G037082P06AtanSeries : QI := ⟨((151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177 : Rat) / (455 * 2 ^ 520)), ((151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS001G037082P06AtanShifted : QI := ⟨((151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177 : Rat) / (455 * 2 ^ 520)), ((151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS001G037082P06AtanPositive : QI := ⟨((43904844136070484499695920910607299186193118382644435232092084826136659561994681564629282466986869258028666337662582308340714366430695899611695457284696214383276627652437493 : Rat) / (8678436279296875 * 2 ^ 520)), ((43904844136097892474234885610274471324746106004620398557967811839114940907075234000338213454907044444219703816301201891345706222320517111373122467908536057236952526341347851 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS001G037082P06AtanValue : QI := ⟨((1620589579275 : Rat) / 1099511627776), ((1620589579277 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_72fd8f7b06acf7d6 : q11EdgeS001G037082P06AtanSeries.lo = N3.frac (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1eca1d71014febb4 : q11EdgeS001G037082P06AtanSeries.hi = N3.frac (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanSeries_exact : atser q11EdgeS001G037082P06AtanRatio = q11EdgeS001G037082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082P06AtanRatio q11EdgeS001G037082P06AtanDown q11EdgeS001G037082P06AtanUp q11EdgeS001G037082P06AtanH0 q11EdgeS001G037082P06AtanP6 q11EdgeS001G037082P06AtanSeries
    q11EdgeS001G037082P06AtanDown_exact q11EdgeS001G037082P06AtanUp_exact q11EdgeS001G037082P06AtanH0_exact q11EdgeS001G037082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P06AtanDown = N3.frac (106853747517) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082P06AtanUp = N3.frac (53426873759) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G037082P06AtanH0 = N3.frac (90095819333951848852874562103071821451412838256386768211319251257416653147411300958347500548357510506166427812039091120207) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc1acc0c0a57166a
  have hBridge7 : q11EdgeS001G037082P06AtanP6 = N3.frac (2215527256523109482329283388707509466235231458634879156539931761433167799719729933803917622227208930449832826468472764944781805739761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4055e001e92116d3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (106853747517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106853747517 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (106853747517 : Int) * (90095819333951848852874562103071821451412838256386768211319251257416653147411300958347500548357510506166427812039091120207 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (9627075931447337963160404538633572939486571901980310243151908975341483829084650534755763957142212476676582349009431775492755474776019 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanH0) = N3.frac (9627075931447337963160404538633572939486571901980310243151908975341483829084650534755763957142212476676582349009431775492755474776019) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (106853747517 : Int) * (2215527256523109482329283388707509466235231458634879156539931761433167799719729933803917622227208930449832826468472764944781805739761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (236737390085552031900561820272494385466986858811027006882723787764588790140746445710110936990933170261894050074320663586000603517171763301923437 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanP6) = N3.frac (236737390085552031900561820272494385466986858811027006882723787764588790140746445710110936990933170261894050074320663586000603517171763301923437) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (236737390085552031900561820272494385466986858811027006882723787764588790140746445710110936990933170261894050074320663586000603517171763301923437 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (236737390085552031900561820272494385466986858811027006882723787764588790140746445710110936990933170261894050074320663586000603517171763301923437 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanP6) / (13 : Rat)) = N3.frac (236737390085552031900561820272494385466986858811027006882723787764588790140746445710110936990933170261894050074320663586000603517171763301923437) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((9627075931447337963160404538633572939486571901980310243151908975341483829084650534755763957142212476676582349009431775492755474776019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (236737390085552031900561820272494385466986858811027006882723787764588790140746445710110936990933170261894050074320663586000603517171763301923437 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanH0) - ((q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanP6) / (13 : Rat))) = N3.frac (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((9627075931447337963160404538633572939486571901980310243151908975341483829084650534755763957142212476676582349009431775492755474776019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (236737390085552031900561820272494385466986858811027006882723787764588790140746445710110936990933170261894050074320663586000603517171763301923437 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (151299468591932440090467467916126744310921631372055804005721298867852478160309929395294371958427229108428692650646445673785964089628987007039542292454135233767 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanH0) + ((q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanP6) / (13 : Rat))) = N3.frac (151299468591932440090467467916126744310921631372055804005721298867852478160309929395294371958427229108428692650646445673785964089628987007039542292454135233767) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((53426873759 : Int) * 1099511627776 - (106853747517 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G037082P06AtanUp - q11EdgeS001G037082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((151299468591932440090467467916126744310921631372055804005721298867852478160309929395294371958427229108428692650646445673785964089628987007039542292454135233767 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanH0) + ((q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P06AtanUp - q11EdgeS001G037082P06AtanDown)) = N3.frac (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082P06AtanSeries.lo = N3.frac (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72fd8f7b06acf7d6
  have hBridge52 : q11EdgeS001G037082P06AtanSeries.hi = N3.frac (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1eca1d71014febb4
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanH0) - ((q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanP6) / (13 : Rat))) = q11EdgeS001G037082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanH0) + ((q11EdgeS001G037082P06AtanDown * q11EdgeS001G037082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P06AtanUp - q11EdgeS001G037082P06AtanDown)) = q11EdgeS001G037082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8d41b23e391a463e : q11EdgeS001G037082P06AtanShifted.lo = N3.frac (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67f5db491cab7901 : q11EdgeS001G037082P06AtanShifted.hi = N3.frac (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanShifted_exact : atanS q11EdgeS001G037082P06AtanReduced = q11EdgeS001G037082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082P06AtanReduced q11EdgeS001G037082P06AtanRatio q11EdgeS001G037082P06AtanIndex q11EdgeS001G037082P06AtanSeries q11EdgeS001G037082P06AtanShifted
    q11EdgeS001G037082P06AtanIndex_exact q11EdgeS001G037082P06AtanRatio_exact q11EdgeS001G037082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P06AtanSeries.lo = N3.frac (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72fd8f7b06acf7d6
  have hBridge5 : q11EdgeS001G037082P06AtanSeries.hi = N3.frac (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1eca1d71014febb4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082P06AtanSeries.lo) = N3.frac (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082P06AtanSeries.hi) = N3.frac (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082P06AtanShifted.lo = N3.frac (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d41b23e391a463e
  have hBridge17 : q11EdgeS001G037082P06AtanShifted.hi = N3.frac (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67f5db491cab7901
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082P06AtanSeries.lo) = q11EdgeS001G037082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082P06AtanSeries.hi) = q11EdgeS001G037082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f4a2f80e739a478e : q11EdgeS001G037082P06AtanPositive.lo = N3.frac (43904844136070484499695920910607299186193118382644435232092084826136659561994681564629282466986869258028666337662582308340714366430695899611695457284696214383276627652437493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f6385aa6c0e4d9c : q11EdgeS001G037082P06AtanPositive.hi = N3.frac (43904844136097892474234885610274471324746106004620398557967811839114940907075234000338213454907044444219703816301201891345706222320517111373122467908536057236952526341347851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P06AtanPositive_exact : atanP q11EdgeS001G037082P06AtanMagnitude = q11EdgeS001G037082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082P06AtanMagnitude q11EdgeS001G037082P06AtanReduced q11EdgeS001G037082P06AtanShifted q11EdgeS001G037082P06AtanPositive
    q11EdgeS001G037082P06AtanReduced_exact q11EdgeS001G037082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P06AtanMagnitude = N3.frac (36518916156701587987) (3549014806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt7 : (1 : Int) * 3549014806250000000 < (36518916156701587987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32969901350451587986 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082P06AtanShifted.lo = N3.frac (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d41b23e391a463e
  have hBridge24 : q11EdgeS001G037082P06AtanShifted.hi = N3.frac (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67f5db491cab7901
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (151299468593352835680861244381405371050477522041171416160633860741493394576939473536457365315581968385322581497524166927446204103046415835973618462268497263847 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43904844136070484499695920910607299186193118382644435232092084826136659561994681564629282466986869258028666337662582308340714366430695899611695457284696214383276627652437493 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P06AtanShifted.hi) = N3.frac (43904844136070484499695920910607299186193118382644435232092084826136659561994681564629282466986869258028666337662582308340714366430695899611695457284696214383276627652437493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (151299468591915868473161479273893704983502556765073114925604526977370687495166408179984519707227521342839327328728113090280761643177966964793340269023000593177 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43904844136097892474234885610274471324746106004620398557967811839114940907075234000338213454907044444219703816301201891345706222320517111373122467908536057236952526341347851 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P06AtanShifted.lo) = N3.frac (43904844136097892474234885610274471324746106004620398557967811839114940907075234000338213454907044444219703816301201891345706222320517111373122467908536057236952526341347851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082P06AtanPositive.lo = N3.frac (43904844136070484499695920910607299186193118382644435232092084826136659561994681564629282466986869258028666337662582308340714366430695899611695457284696214383276627652437493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4a2f80e739a478e
  have hBridge46 : q11EdgeS001G037082P06AtanPositive.hi = N3.frac (43904844136097892474234885610274471324746106004620398557967811839114940907075234000338213454907044444219703816301201891345706222320517111373122467908536057236952526341347851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f6385aa6c0e4d9c
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (43904844136070484499695920910607299186193118382644435232092084826136659561994681564629282466986869258028666337662582308340714366430695899611695457284696214383276627652437493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43904844136070484499695920910607299186193118382644435232092084826136659561994681564629282466986869258028666337662582308340714366430695899611695457284696214383276627652437493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P06AtanShifted.hi) = q11EdgeS001G037082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (43904844136097892474234885610274471324746106004620398557967811839114940907075234000338213454907044444219703816301201891345706222320517111373122467908536057236952526341347851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43904844136097892474234885610274471324746106004620398557967811839114940907075234000338213454907044444219703816301201891345706222320517111373122467908536057236952526341347851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P06AtanShifted.lo) = q11EdgeS001G037082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082P06AtanValue_exact : atanI q11EdgeS001G037082P06AtanArgument = q11EdgeS001G037082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082P06AtanArgument q11EdgeS001G037082P06AtanMagnitude q11EdgeS001G037082P06AtanPositive q11EdgeS001G037082P06AtanValue
    q11EdgeS001G037082P06AtanMagnitude_exact q11EdgeS001G037082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P06AtanArgument = N3.frac (36518916156701587987) (3549014806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt7 : (0 : Int) * 3549014806250000000 ≤ (36518916156701587987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36518916156701587987 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P06AtanPositive.lo = N3.frac (43904844136070484499695920910607299186193118382644435232092084826136659561994681564629282466986869258028666337662582308340714366430695899611695457284696214383276627652437493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4a2f80e739a478e
  have hBridge10 : q11EdgeS001G037082P06AtanPositive.hi = N3.frac (43904844136097892474234885610274471324746106004620398557967811839114940907075234000338213454907044444219703816301201891345706222320517111373122467908536057236952526341347851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f6385aa6c0e4d9c
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1620589579275 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (43904844136070484499695920910607299186193118382644435232092084826136659561994681564629282466986869258028666337662582308340714366430695899611695457284696214383276627652437493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18806929744118829157493930996292682433980943411100755038099599922931107251974072778120039500918981270072526118318076910711025042482614470040067352201708822627401502522605568 rfl
  have hInt13 : (43904844136070484499695920910607299186193118382644435232092084826136659561994681564629282466986869258028666337662582308340714366430695899611695457284696214383276627652437493 : Int) * 1099511627776 < ((1620589579275 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10980924787736061859626095244838469851190499207891134546198351526743710295308465671317718339246746560000542707242719735472851992084942606745222248861612777372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS001G037082P06AtanPositive.lo) = N3.frac (1620589579275) 1099511627776 := root129_rdn_cert (1620589579275 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1620589579277 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (43904844136097892474234885610274471324746106004620398557967811839114940907075234000338213454907044444219703816301201891345706222320517111373122467908536057236952526341347851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19154461911644178209229308246351955615580286771408214180966047937669268132339833397641893380744748880170903460206221267567681461334466012886568598707615575210893466849509375 rfl
  have hInt17 : (43904844136097892474234885610274471324746106004620398557967811839114940907075234000338213454907044444219703816301201891345706222320517111373122467908536057236952526341347851 : Int) * 1099511627776 ≤ (1620589579277 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10633392620210712807890717994779196669591155847583675403331903512005549414942705051795864459420978949902165365354575378616195573233091063898721002355706024789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS001G037082P06AtanPositive.hi) = N3.frac (1620589579277) 1099511627776 := root129_rup_cert (1620589579277 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082P06AtanValue.lo = N3.frac (1620589579275) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G037082P06AtanValue.hi = N3.frac (1620589579277) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1620589579275 : Int) * 1099511627776 = (1620589579275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082P06AtanPositive.lo) = q11EdgeS001G037082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1620589579277 : Int) * 1099511627776 = (1620589579277 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082P06AtanPositive.hi) = q11EdgeS001G037082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082P06 : EV := ⟨⟨((-49690452771 : Rat) / 68719476736), ((-795047244333 : Rat) / 1099511627776)⟩, ⟨((746122548057 : Rat) / 2199023255552), ((746122548059 : Rat) / 2199023255552)⟩, ⟨((1620589579275 : Rat) / 1099511627776), ((1620589579277 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G037082P06AtU_exact : edge q11EdgeS001G037082P06U q11EdgeS001G037082Y = q11EdgeS001G037082P06 := by
  refine q11Edge082_exact q11EdgeS001G037082P06U q11EdgeS001G037082Y q11EdgeS001G037082P06LogArgument q11EdgeS001G037082P06AtanArgument q11EdgeS001G037082P06LogValue q11EdgeS001G037082P06AtanValue q11EdgeS001G037082P06
    q11EdgeS001G037082P06LogArgument_exact q11EdgeS001G037082P06AtanArgument_exact q11EdgeS001G037082P06LogValue_exact q11EdgeS001G037082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P06U = N3.frac (109556748470104763961) (78401692340371445000) := rfl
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
  have hInt17 : 0 < (78401692340371445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78401692340371444999 rfl
  have hInt18 : (0 : Int) * 78401692340371445000 ≤ (109556748470104763961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109556748470104763961 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082P06LogValue.lo = N3.frac (746122548057) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G037082P06LogValue.hi = N3.frac (746122548059) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (746122548057 : Int) * (2199023255552 : Int) = (746122548057 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.lo) = N3.frac (746122548057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (746122548059 : Int) * (2199023255552 : Int) = (746122548059 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.hi) = N3.frac (746122548059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082P06AtanValue.lo = N3.frac (1620589579275) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G037082P06AtanValue.hi = N3.frac (1620589579277) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((746122548057 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452900707495 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1452900707495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34481428946221983412967702528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (109556748470104763961 : Int) * (-1452900707495 : Int) * (34481428946221983412967702528000 : Int) = (-31835015472613394083141375717539 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.lo) - (1 : Rat))) = N3.frac (-31835015472613394083141375717539) (34481428946221983412967702528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (1620589579275 : Int) * (1077544654569436981655240704 : Int) = (215681115438803742767578125 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082P06AtanValue.lo) = N3.frac (215681115438803742767578125) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34481428946221983412967702528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34481428946221983412967702528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-31835015472613394083141375717539 : Int) * 1077544654569436981655240704 + (215681115438803742767578125 : Int) * 34481428946221983412967702528000) * (34481428946221983412967702528000 : Int) = (-24933219778571674314578875717539 : Int) * 34481428946221983412967702528000 * 1077544654569436981655240704 := rfl
  have hBridge57 : ((q11EdgeS001G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P06AtanValue.lo)) = N3.frac (-24933219778571674314578875717539) (34481428946221983412967702528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((746122548059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452900707493 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1452900707493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (109556748470104763961 : Int) * (-1452900707493 : Int) * (172407144731109917064838512640000 : Int) = (-159175077362847856918766669059773 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.hi) - (1 : Rat))) = N3.frac (-159175077362847856918766669059773) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (1620589579277 : Int) * (1077544654569436981655240704 : Int) = (215681115439069918878046875 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082P06AtanValue.hi) = N3.frac (215681115439069918878046875) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-159175077362847856918766669059773 : Int) * 1077544654569436981655240704 + (215681115439069918878046875 : Int) * 172407144731109917064838512640000) * (172407144731109917064838512640000 : Int) = (-124666098892596669898279169059773 : Int) * 172407144731109917064838512640000 * 1077544654569436981655240704 := rfl
  have hBridge77 : ((q11EdgeS001G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P06AtanValue.hi)) = N3.frac (-124666098892596669898279169059773) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34481428946221983412967702528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-795047244336 : Int) * 34481428946221983412967702528000 ≤ (-24933219778571674314578875717539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27272340715923454520074998644736 rfl
  have hInt80 : (-24933219778571674314578875717539 : Int) * 1099511627776 < ((-795047244336 : Int)+1) * 34481428946221983412967702528000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7209088230298528892892703883263 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P06AtanValue.lo))) = N3.frac (-795047244336) 1099511627776 := root129_rdn_cert (-795047244336 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172407144731109917064838512640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-795047244333 : Int)-1) * 172407144731109917064838512640000 < (-124666098892596669898279169059773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79291448365271564963520710705151 rfl
  have hInt84 : (-124666098892596669898279169059773 : Int) * 1099511627776 ≤ (-795047244333 : Int) * 172407144731109917064838512640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93115696365838352101317801934848 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P06AtanValue.hi))) = N3.frac (-795047244333) 1099511627776 := root129_rup_cert (-795047244333 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082P06.g.lo = N3.frac (-49690452771) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-795047244336 : Int) * 68719476736 = (-49690452771 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P06AtanValue.lo))) = q11EdgeS001G037082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082P06.g.hi = N3.frac (-795047244333) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-795047244333 : Int) * 1099511627776 = (-795047244333 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P06AtanValue.hi))) = q11EdgeS001G037082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082P06.l.lo = N3.frac (746122548057) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746122548057 : Int) * 2199023255552 = (746122548057 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.lo) = q11EdgeS001G037082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082P06.l.hi = N3.frac (746122548059) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (746122548059 : Int) * 2199023255552 = (746122548059 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P06LogValue.hi) = q11EdgeS001G037082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082P06.a.lo = N3.frac (1620589579275) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1620589579275 : Int) * 1099511627776 = (1620589579275 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G037082P06AtanValue.lo = q11EdgeS001G037082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082P06.a.hi = N3.frac (1620589579277) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1620589579277 : Int) * 1099511627776 = (1620589579277 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G037082P06AtanValue.hi = q11EdgeS001G037082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082P06_exact : edge (q11EdgeS001G037082X - pinnedEdge 6) q11EdgeS001G037082Y = q11EdgeS001G037082P06 := by
  rw [q11EdgeS001G037082P06U_exact]
  exact q11EdgeS001G037082P06AtU_exact

end Li2Lean.P0.Q11Data
end
