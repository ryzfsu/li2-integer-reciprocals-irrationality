/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G026.Coordinates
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
def q11EdgeS001G026082P01U : Rat := ((5075078303107972018303 : Rat) / 2506515035971111922500)
def q11EdgeS001G026082P01LogArgument : Rat := ((25841833533017562785808631316354423366999809 : Rat) / 6282617625549264494771067941021646006250000)
def q11EdgeS001G026082P01AtanArgument : Rat := ((5075078303107972018303 : Rat) / 292256309325000000000)
theorem q11EdgeS001G026082P01U_exact : q11EdgeS001G026082X - pinnedEdge 1 = q11EdgeS001G026082P01U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 32 - (12 : Int) * 5013030071942223845000) * (2506515035971111922500 : Int) = (5075078303107972018303 : Int) * 5013030071942223845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G026082X - pinnedEdge 1) = N3.frac (5075078303107972018303) (2506515035971111922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082P01U = N3.frac (5075078303107972018303) (2506515035971111922500) := rfl
  have hInt9 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5075078303107972018303 : Int) * 2506515035971111922500 = (5075078303107972018303 : Int) * 2506515035971111922500 := rfl
  have hBridge12 : (q11EdgeS001G026082X - pinnedEdge 1) = q11EdgeS001G026082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082P01LogArgument_exact : q11EdgeS001G026082P01U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082P01LogArgument := by
  have hBridge1 : q11EdgeS001G026082P01U = N3.frac (5075078303107972018303) (2506515035971111922500) := rfl
  have hInt2 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5075078303107972018303 : Int) * (5075078303107972018303 : Int) * (6282617625549264494771067941021646006250000 : Int) = (25756419782677292703853006316354423366999809 : Int) * 2506515035971111922500 * 2506515035971111922500 := rfl
  have hBridge6 : (q11EdgeS001G026082P01U * q11EdgeS001G026082P01U) = N3.frac (25756419782677292703853006316354423366999809) (6282617625549264494771067941021646006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01U ^ 2) = (q11EdgeS001G026082P01U * q11EdgeS001G026082P01U) := pow_two q11EdgeS001G026082P01U
  have hBridge8 : (q11EdgeS001G026082P01U ^ 2) = N3.frac (25756419782677292703853006316354423366999809) (6282617625549264494771067941021646006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt10 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116902523730000000 : Int) * (116902523730000000 : Int) * (1005218820087882319163370870563463361 : Int) = (13666200054443213112900000000000000 : Int) * 1002606014388444769 * 1002606014388444769 := rfl
  have hBridge14 : (q11EdgeS001G026082Y * q11EdgeS001G026082Y) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G026082Y ^ 2) = (q11EdgeS001G026082Y * q11EdgeS001G026082Y) := pow_two q11EdgeS001G026082Y
  have hBridge16 : (q11EdgeS001G026082Y ^ 2) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := hBridge15.trans hBridge14
  have hInt17 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25756419782677292703853006316354423366999809 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 6282617625549264494771067941021646006250000) * (6282617625549264494771067941021646006250000 : Int) = (25841833533017562785808631316354423366999809 : Int) * 6282617625549264494771067941021646006250000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082P01U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (25841833533017562785808631316354423366999809) (6282617625549264494771067941021646006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082P01LogArgument = N3.frac (25841833533017562785808631316354423366999809) (6282617625549264494771067941021646006250000) := rfl
  have hInt23 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25841833533017562785808631316354423366999809 : Int) * 6282617625549264494771067941021646006250000 = (25841833533017562785808631316354423366999809 : Int) * 6282617625549264494771067941021646006250000 := rfl
  have hBridge26 : ((q11EdgeS001G026082P01U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082P01AtanArgument_exact : q11EdgeS001G026082P01U / q11EdgeS001G026082Y = q11EdgeS001G026082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G026082P01U = N3.frac (5075078303107972018303) (2506515035971111922500) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (292256309325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5075078303107972018303 : Int) * 1002606014388444769 * (292256309325000000000 : Int) = (5075078303107972018303 : Int) * 2506515035971111922500 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082P01U / q11EdgeS001G026082Y) = N3.frac (5075078303107972018303) (292256309325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082P01AtanArgument = N3.frac (5075078303107972018303) (292256309325000000000) := rfl
  have hInt10 : (292256309325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (292256309325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075078303107972018303 : Int) * 292256309325000000000 = (5075078303107972018303 : Int) * 292256309325000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082P01U / q11EdgeS001G026082Y) = q11EdgeS001G026082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082P01LogK : Int := 2
def q11EdgeS001G026082P01LogDown : Rat := ((1130635276013 : Rat) / 1099511627776)
def q11EdgeS001G026082P01LogUp : Rat := ((565317638007 : Rat) / 549755813888)
def q11EdgeS001G026082P01LogY : Rat := ((31123648237 : Rat) / 2230146903789)
theorem q11EdgeS001G026082P01LogK_exact : logRed q11EdgeS001G026082P01LogArgument = q11EdgeS001G026082P01LogK := by
  have hBridge1 : q11EdgeS001G026082P01LogArgument = N3.frac (25841833533017562785808631316354423366999809) (6282617625549264494771067941021646006250000) := rfl
  have hInt2 : (6282617625549264494771067941021646006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1656584566753895987923227412716595853236911 : Int) * 25841833533017562785808631316354423366999809 + (6813908653827641220623793276176586579017179 : Int) * 6282617625549264494771067941021646006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082P01LogArgument.num = (25841833533017562785808631316354423366999809 : Int) ∧ q11EdgeS001G026082P01LogArgument.den = (6282617625549264494771067941021646006250000 : Nat) := N3.canonical hInt2 (-1656584566753895987923227412716595853236911) (6813908653827641220623793276176586579017179) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25841833533017562785808631316354423366999809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25841833533017562785808631316354423366999809 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25841833533017562785808631316354423366999809 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6282617625549264494771067941021646006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6282617625549264494771067941021646006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6282617625549264494771067941021646006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25841833533017562785808631316354423366999809 : Int) * 1 * (25130470502197057979084271764086584025000000 : Int) = (25841833533017562785808631316354423366999809 : Int) * 6282617625549264494771067941021646006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082P01LogArgument / pow2z (2 : Int)) = N3.frac (25841833533017562785808631316354423366999809) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25841833533017562785808631316354423366999809 : Int) * 3 ≤ (4 : Int) * 25130470502197057979084271764086584025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22996381409735543558911193107283065999000573 rfl
  have hBridge42 : (q11EdgeS001G026082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt45 : (2 : Int) * 25130470502197057979084271764086584025000000 ≤ (25841833533017562785808631316354423366999809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27264559594658572399257350420890102050999427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G026082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G026082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25841833533017562785808631316354423366999809 : Int) - (Nat.log2 6282617625549264494771067941021646006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G026082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G026082P01LogDown_exact : rdn (q11EdgeS001G026082P01LogArgument / pow2z q11EdgeS001G026082P01LogK) = q11EdgeS001G026082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G026082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P01LogArgument = N3.frac (25841833533017562785808631316354423366999809) (6282617625549264494771067941021646006250000) := rfl
  have hInt10 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25841833533017562785808631316354423366999809 : Int) * 1 * (25130470502197057979084271764086584025000000 : Int) = (25841833533017562785808631316354423366999809 : Int) * 6282617625549264494771067941021646006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P01LogArgument / pow2z q11EdgeS001G026082P01LogK) = N3.frac (25841833533017562785808631316354423366999809) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25130470502197057979084271764086584025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1130635276013 : Int) * 25130470502197057979084271764086584025000000 ≤ (25841833533017562785808631316354423366999809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16436128722219864100364296451619142746094784 rfl
  have hInt18 : (25841833533017562785808631316354423366999809 : Int) * 1099511627776 < ((1130635276013 : Int)+1) * 25130470502197057979084271764086584025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8694341779977193878719975312467441278905215 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082P01LogArgument / pow2z q11EdgeS001G026082P01LogK)) = N3.frac (1130635276013) 1099511627776 := root129_rdn_cert (1130635276013 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P01LogDown = N3.frac (1130635276013) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130635276013 : Int) * 1099511627776 = (1130635276013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082P01LogArgument / pow2z q11EdgeS001G026082P01LogK)) = q11EdgeS001G026082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P01LogUp_exact : rup (q11EdgeS001G026082P01LogArgument / pow2z q11EdgeS001G026082P01LogK) = q11EdgeS001G026082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G026082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P01LogArgument = N3.frac (25841833533017562785808631316354423366999809) (6282617625549264494771067941021646006250000) := rfl
  have hInt10 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25841833533017562785808631316354423366999809 : Int) * 1 * (25130470502197057979084271764086584025000000 : Int) = (25841833533017562785808631316354423366999809 : Int) * 6282617625549264494771067941021646006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P01LogArgument / pow2z q11EdgeS001G026082P01LogK) = N3.frac (25841833533017562785808631316354423366999809) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25130470502197057979084271764086584025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1130635276014 : Int)-1) * 25130470502197057979084271764086584025000000 < (25841833533017562785808631316354423366999809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16436128722219864100364296451619142746094783 rfl
  have hInt18 : (25841833533017562785808631316354423366999809 : Int) * 1099511627776 ≤ (1130635276014 : Int) * 25130470502197057979084271764086584025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8694341779977193878719975312467441278905216 rfl
  have hBridge19 : (rup (q11EdgeS001G026082P01LogArgument / pow2z q11EdgeS001G026082P01LogK)) = N3.frac (1130635276014) 1099511627776 := root129_rup_cert (1130635276014 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P01LogUp = N3.frac (565317638007) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130635276014 : Int) * 549755813888 = (565317638007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082P01LogArgument / pow2z q11EdgeS001G026082P01LogK)) = q11EdgeS001G026082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P01LogY_exact : logCoordinate q11EdgeS001G026082P01LogDown = q11EdgeS001G026082P01LogY := by
  have hBridge1 : q11EdgeS001G026082P01LogDown = N3.frac (1130635276013) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1130635276013 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (31123648237 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082P01LogDown - (1 : Rat)) = N3.frac (31123648237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1130635276013 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2230146903789 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082P01LogDown + (1 : Rat)) = N3.frac (2230146903789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31123648237 : Int) * 1099511627776 * (2230146903789 : Int) = (31123648237 : Int) * 1099511627776 * (2230146903789 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082P01LogDown - (1 : Rat)) / (q11EdgeS001G026082P01LogDown + (1 : Rat))) = N3.frac (31123648237) (2230146903789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082P01LogDown = ((q11EdgeS001G026082P01LogDown - (1 : Rat)) / (q11EdgeS001G026082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082P01LogDown = N3.frac (31123648237) (2230146903789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt23 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31123648237 : Int) * 2230146903789 = (31123648237 : Int) * 2230146903789 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082P01LogDown = q11EdgeS001G026082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082P01LogH0 : Rat := ((15217135911824652615627088632565281200918337768872778935398358671927114090344602381561933463146990724495360271191804008249116 : Rat) / 15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005)
def q11EdgeS001G026082P01LogH1 : Rat := ((1019922750460377769960311661980482311527709455511292699126354028400034412283553539336385032178276119 : Rat) / 3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405)
def q11EdgeS001G026082P01LogH2 : Rat := ((123044230329266118357882891372280778562656098790564224387357967583840999136 : Rat) / 615135561721156943527747296033903540016453912728256896101788008045895043805)
def q11EdgeS001G026082P01LogH3 : Rat := ((3534285602764405690510946599336150352751381236675 : Rat) / 24736251451583627985331478775348210596251039623441)
def q11EdgeS001G026082P01LogH4 : Rat := ((552705307783762828959548 : Rat) / 4973555212479663222556521)
def q11EdgeS001G026082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P01LogP1 : Rat := ((968681479580513208169 : Rat) / 4973555212479663222556521)
def q11EdgeS001G026082P01LogP2 : Rat := ((938343808882292227473359188760664728332561 : Rat) / 24736251451583627985331478775348210596251039623441)
def q11EdgeS001G026082P01LogP3 : Rat := ((908956269143313146678876471132053749711047121895054816053890809 : Rat) / 123027112344231388705549459206780708003290782545651379220357601609179008761)
def q11EdgeS001G026082P01LogP4 : Rat := ((880489103667727761770747734126847678458910986170501103472788166770184829327412818721 : Rat) / 611882135875973142599340618770627835588100073916999494813845938225820872459409033254209399076680481)
def q11EdgeS001G026082P01LogP5 : Rat := ((852913487695374407169447441605936102213258126629961725510989664847984179459341018692167302251382933331849 : Rat) / 3043229586309135766066006090354458729768994874887401012835561615319205541993187614447457736585814193955687225564523079966601)
def q11EdgeS001G026082P01LogP6 : Rat := ((826201499214931127228301254635156727397125311682918186477447432892723206334381260062594354715916286916886090270076507294674481 : Rat) / 15135670371760131342881585648895166434519346587794698344662134824607953906727297402800768186578051361631379640536845167535114109362949437034514755121)
theorem q11EdgeS001G026082P01LogH6_exact : hsum (q11EdgeS001G026082P01LogY ^ 2) 6 0 = q11EdgeS001G026082P01LogH6 := by
  have hBridge1 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt2 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge6 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge8 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082P01LogH5_exact : hsum (q11EdgeS001G026082P01LogY ^ 2) 5 1 = q11EdgeS001G026082P01LogH5 := by
  have hBridge1 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt2 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge6 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge8 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (968681479580513208169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4973555212479663222556521 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH6)) = q11EdgeS001G026082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P01LogY ^ 2) 5 0 q11EdgeS001G026082P01LogH6 q11EdgeS001G026082P01LogH5 q11EdgeS001G026082P01LogH6_exact hBridge32
theorem q11EdgeS001G026082P01LogH4_exact : hsum (q11EdgeS001G026082P01LogY ^ 2) 4 2 = q11EdgeS001G026082P01LogH4 := by
  have hBridge1 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt2 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge6 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge8 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P01LogH4 = N3.frac (552705307783762828959548) (4973555212479663222556521) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (968681479580513208169 : Int) * (1 : Int) * (4973555212479663222556521 : Int) = (88061952689137564379 : Int) * 4973555212479663222556521 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH5) = N3.frac (88061952689137564379) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4973555212479663222556521 + (88061952689137564379 : Int) * 9) * (4973555212479663222556521 : Int) = (552705307783762828959548 : Int) * 9 * 4973555212479663222556521 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH5)) = N3.frac (552705307783762828959548) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (552705307783762828959548 : Int) * 4973555212479663222556521 = (552705307783762828959548 : Int) * 4973555212479663222556521 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH5)) = q11EdgeS001G026082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P01LogY ^ 2) 4 1 q11EdgeS001G026082P01LogH5 q11EdgeS001G026082P01LogH4 q11EdgeS001G026082P01LogH5_exact hBridge32
theorem q11EdgeS001G026082P01LogH3_exact : hsum (q11EdgeS001G026082P01LogY ^ 2) 3 3 = q11EdgeS001G026082P01LogH3 := by
  have hBridge1 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt2 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge6 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge8 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P01LogH3 = N3.frac (3534285602764405690510946599336150352751381236675) (24736251451583627985331478775348210596251039623441) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P01LogH4 = N3.frac (552705307783762828959548) (4973555212479663222556521) := rfl
  have hInt19 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24736251451583627985331478775348210596251039623441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (968681479580513208169 : Int) * (552705307783762828959548 : Int) * (24736251451583627985331478775348210596251039623441 : Int) = (535395395315978320735345714977410429804147612 : Int) * 4973555212479663222556521 * 4973555212479663222556521 := rfl
  have hBridge23 : ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH4) = N3.frac (535395395315978320735345714977410429804147612) (24736251451583627985331478775348210596251039623441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24736251451583627985331478775348210596251039623441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24736251451583627985331478775348210596251039623441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24736251451583627985331478775348210596251039623441 + (535395395315978320735345714977410429804147612 : Int) * 7) * (24736251451583627985331478775348210596251039623441 : Int) = (3534285602764405690510946599336150352751381236675 : Int) * 7 * 24736251451583627985331478775348210596251039623441 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH4)) = N3.frac (3534285602764405690510946599336150352751381236675) (24736251451583627985331478775348210596251039623441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24736251451583627985331478775348210596251039623441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24736251451583627985331478775348210596251039623441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3534285602764405690510946599336150352751381236675 : Int) * 24736251451583627985331478775348210596251039623441 = (3534285602764405690510946599336150352751381236675 : Int) * 24736251451583627985331478775348210596251039623441 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH4)) = q11EdgeS001G026082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P01LogY ^ 2) 3 2 q11EdgeS001G026082P01LogH4 q11EdgeS001G026082P01LogH3 q11EdgeS001G026082P01LogH4_exact hBridge32
theorem q11EdgeS001G026082P01LogH2_exact : hsum (q11EdgeS001G026082P01LogY ^ 2) 2 4 = q11EdgeS001G026082P01LogH2 := by
  have hBridge1 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt2 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge6 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge8 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P01LogH2 = N3.frac (123044230329266118357882891372280778562656098790564224387357967583840999136) (615135561721156943527747296033903540016453912728256896101788008045895043805) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P01LogH3 = N3.frac (3534285602764405690510946599336150352751381236675) (24736251451583627985331478775348210596251039623441) := rfl
  have hInt19 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24736251451583627985331478775348210596251039623441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123027112344231388705549459206780708003290782545651379220357601609179008761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (968681479580513208169 : Int) * (3534285602764405690510946599336150352751381236675 : Int) * (123027112344231388705549459206780708003290782545651379220357601609179008761 : Int) = (3423597006945930466686433100014111873063248982569033400073194932398075 : Int) * 4973555212479663222556521 * 24736251451583627985331478775348210596251039623441 := rfl
  have hBridge23 : ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH3) = N3.frac (3423597006945930466686433100014111873063248982569033400073194932398075) (123027112344231388705549459206780708003290782545651379220357601609179008761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123027112344231388705549459206780708003290782545651379220357601609179008761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (615135561721156943527747296033903540016453912728256896101788008045895043805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123027112344231388705549459206780708003290782545651379220357601609179008761 + (3423597006945930466686433100014111873063248982569033400073194932398075 : Int) * 5) * (615135561721156943527747296033903540016453912728256896101788008045895043805 : Int) = (123044230329266118357882891372280778562656098790564224387357967583840999136 : Int) * 5 * 123027112344231388705549459206780708003290782545651379220357601609179008761 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH3)) = N3.frac (123044230329266118357882891372280778562656098790564224387357967583840999136) (615135561721156943527747296033903540016453912728256896101788008045895043805) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (615135561721156943527747296033903540016453912728256896101788008045895043805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (615135561721156943527747296033903540016453912728256896101788008045895043805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123044230329266118357882891372280778562656098790564224387357967583840999136 : Int) * 615135561721156943527747296033903540016453912728256896101788008045895043805 = (123044230329266118357882891372280778562656098790564224387357967583840999136 : Int) * 615135561721156943527747296033903540016453912728256896101788008045895043805 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH3)) = q11EdgeS001G026082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P01LogY ^ 2) 2 3 q11EdgeS001G026082P01LogH3 q11EdgeS001G026082P01LogH2 q11EdgeS001G026082P01LogH3_exact hBridge32
theorem q11EdgeS001G026082P01LogH1_exact : hsum (q11EdgeS001G026082P01LogY ^ 2) 1 5 = q11EdgeS001G026082P01LogH1 := by
  have hBridge1 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt2 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge6 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge8 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P01LogH1 = N3.frac (1019922750460377769960311661980482311527709455511292699126354028400034412283553539336385032178276119) (3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P01LogH2 = N3.frac (123044230329266118357882891372280778562656098790564224387357967583840999136) (615135561721156943527747296033903540016453912728256896101788008045895043805) := rfl
  have hInt19 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (615135561721156943527747296033903540016453912728256896101788008045895043805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (968681479580513208169 : Int) * (123044230329266118357882891372280778562656098790564224387357967583840999136 : Int) * (3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 : Int) = (119190667089198961410630696102585547542665649626874436610798023666291517871817246036033717141984 : Int) * 4973555212479663222556521 * 615135561721156943527747296033903540016453912728256896101788008045895043805 := rfl
  have hBridge23 : ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH2) = N3.frac (119190667089198961410630696102585547542665649626874436610798023666291517871817246036033717141984) (3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 + (119190667089198961410630696102585547542665649626874436610798023666291517871817246036033717141984 : Int) * 3) * (3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 : Int) = (1019922750460377769960311661980482311527709455511292699126354028400034412283553539336385032178276119 : Int) * 3 * 3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH2)) = N3.frac (1019922750460377769960311661980482311527709455511292699126354028400034412283553539336385032178276119) (3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1019922750460377769960311661980482311527709455511292699126354028400034412283553539336385032178276119 : Int) * 3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 = (1019922750460377769960311661980482311527709455511292699126354028400034412283553539336385032178276119 : Int) * 3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH2)) = q11EdgeS001G026082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P01LogY ^ 2) 1 4 q11EdgeS001G026082P01LogH2 q11EdgeS001G026082P01LogH1 q11EdgeS001G026082P01LogH2_exact hBridge32
theorem q11EdgeS001G026082P01LogH0_exact : hsum (q11EdgeS001G026082P01LogY ^ 2) 0 6 = q11EdgeS001G026082P01LogH0 := by
  have hBridge1 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt2 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge6 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge8 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P01LogH0 = N3.frac (15217135911824652615627088632565281200918337768872778935398358671927114090344602381561933463146990724495360271191804008249116) (15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P01LogH1 = N3.frac (1019922750460377769960311661980482311527709455511292699126354028400034412283553539336385032178276119) (3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405) := rfl
  have hInt19 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (968681479580513208169 : Int) * (1019922750460377769960311661980482311527709455511292699126354028400034412283553539336385032178276119 : Int) * (15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 : Int) = (987980278973785297058180792987552073363394435773871220550595331086380378664309324644780217919754716924143369188608416111 : Int) * 4973555212479663222556521 * 3059410679379865712996703093853139177940500369584997474069229691129104362297045166271046995383402405 := rfl
  have hBridge23 : ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH1) = N3.frac (987980278973785297058180792987552073363394435773871220550595331086380378664309324644780217919754716924143369188608416111) (15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 + (987980278973785297058180792987552073363394435773871220550595331086380378664309324644780217919754716924143369188608416111 : Int) * 1) * (15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 : Int) = (15217135911824652615627088632565281200918337768872778935398358671927114090344602381561933463146990724495360271191804008249116 : Int) * 1 * 15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH1)) = N3.frac (15217135911824652615627088632565281200918337768872778935398358671927114090344602381561933463146990724495360271191804008249116) (15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15217135911824652615627088632565281200918337768872778935398358671927114090344602381561933463146990724495360271191804008249116 : Int) * 15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 = (15217135911824652615627088632565281200918337768872778935398358671927114090344602381561933463146990724495360271191804008249116 : Int) * 15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P01LogY ^ 2) * q11EdgeS001G026082P01LogH1)) = q11EdgeS001G026082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P01LogY ^ 2) 0 5 q11EdgeS001G026082P01LogH1 q11EdgeS001G026082P01LogH0 q11EdgeS001G026082P01LogH1_exact hBridge32
theorem q11EdgeS001G026082P01LogP0_exact : (q11EdgeS001G026082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P01LogP0 := by
  have hBridge1 : q11EdgeS001G026082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082P01LogP1_exact : (q11EdgeS001G026082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P01LogP1 := by
  have hBridge1 : q11EdgeS001G026082P01LogP1 = N3.frac (968681479580513208169) (4973555212479663222556521) := rfl
  have hBridge2 : q11EdgeS001G026082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt4 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge8 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge10 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (968681479580513208169 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 1 * 4973555212479663222556521 := rfl
  have hBridge15 : (q11EdgeS001G026082P01LogP0 * (q11EdgeS001G026082P01LogY ^ 2)) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (968681479580513208169 : Int) * 4973555212479663222556521 = (968681479580513208169 : Int) * 4973555212479663222556521 := rfl
  have hBridge19 : (q11EdgeS001G026082P01LogP0 * (q11EdgeS001G026082P01LogY ^ 2)) = q11EdgeS001G026082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P01LogY ^ 2) 0 q11EdgeS001G026082P01LogP0 q11EdgeS001G026082P01LogP1 q11EdgeS001G026082P01LogP0_exact hBridge19
theorem q11EdgeS001G026082P01LogP2_exact : (q11EdgeS001G026082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P01LogP2 := by
  have hBridge1 : q11EdgeS001G026082P01LogP2 = N3.frac (938343808882292227473359188760664728332561) (24736251451583627985331478775348210596251039623441) := rfl
  have hBridge2 : q11EdgeS001G026082P01LogP1 = N3.frac (968681479580513208169) (4973555212479663222556521) := rfl
  have hBridge3 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt4 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge8 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge10 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge9.trans hBridge8
  have hInt11 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24736251451583627985331478775348210596251039623441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (968681479580513208169 : Int) * (968681479580513208169 : Int) * (24736251451583627985331478775348210596251039623441 : Int) = (938343808882292227473359188760664728332561 : Int) * 4973555212479663222556521 * 4973555212479663222556521 := rfl
  have hBridge15 : (q11EdgeS001G026082P01LogP1 * (q11EdgeS001G026082P01LogY ^ 2)) = N3.frac (938343808882292227473359188760664728332561) (24736251451583627985331478775348210596251039623441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24736251451583627985331478775348210596251039623441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24736251451583627985331478775348210596251039623441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (938343808882292227473359188760664728332561 : Int) * 24736251451583627985331478775348210596251039623441 = (938343808882292227473359188760664728332561 : Int) * 24736251451583627985331478775348210596251039623441 := rfl
  have hBridge19 : (q11EdgeS001G026082P01LogP1 * (q11EdgeS001G026082P01LogY ^ 2)) = q11EdgeS001G026082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P01LogY ^ 2) 1 q11EdgeS001G026082P01LogP1 q11EdgeS001G026082P01LogP2 q11EdgeS001G026082P01LogP1_exact hBridge19
theorem q11EdgeS001G026082P01LogP3_exact : (q11EdgeS001G026082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P01LogP3 := by
  have hBridge1 : q11EdgeS001G026082P01LogP3 = N3.frac (908956269143313146678876471132053749711047121895054816053890809) (123027112344231388705549459206780708003290782545651379220357601609179008761) := rfl
  have hBridge2 : q11EdgeS001G026082P01LogP2 = N3.frac (938343808882292227473359188760664728332561) (24736251451583627985331478775348210596251039623441) := rfl
  have hBridge3 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt4 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge8 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge10 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge9.trans hBridge8
  have hInt11 : (24736251451583627985331478775348210596251039623441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123027112344231388705549459206780708003290782545651379220357601609179008761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (938343808882292227473359188760664728332561 : Int) * (968681479580513208169 : Int) * (123027112344231388705549459206780708003290782545651379220357601609179008761 : Int) = (908956269143313146678876471132053749711047121895054816053890809 : Int) * 24736251451583627985331478775348210596251039623441 * 4973555212479663222556521 := rfl
  have hBridge15 : (q11EdgeS001G026082P01LogP2 * (q11EdgeS001G026082P01LogY ^ 2)) = N3.frac (908956269143313146678876471132053749711047121895054816053890809) (123027112344231388705549459206780708003290782545651379220357601609179008761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123027112344231388705549459206780708003290782545651379220357601609179008761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123027112344231388705549459206780708003290782545651379220357601609179008761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (908956269143313146678876471132053749711047121895054816053890809 : Int) * 123027112344231388705549459206780708003290782545651379220357601609179008761 = (908956269143313146678876471132053749711047121895054816053890809 : Int) * 123027112344231388705549459206780708003290782545651379220357601609179008761 := rfl
  have hBridge19 : (q11EdgeS001G026082P01LogP2 * (q11EdgeS001G026082P01LogY ^ 2)) = q11EdgeS001G026082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P01LogY ^ 2) 2 q11EdgeS001G026082P01LogP2 q11EdgeS001G026082P01LogP3 q11EdgeS001G026082P01LogP2_exact hBridge19
theorem q11EdgeS001G026082P01LogP4_exact : (q11EdgeS001G026082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P01LogP4 := by
  have hBridge1 : q11EdgeS001G026082P01LogP4 = N3.frac (880489103667727761770747734126847678458910986170501103472788166770184829327412818721) (611882135875973142599340618770627835588100073916999494813845938225820872459409033254209399076680481) := rfl
  have hBridge2 : q11EdgeS001G026082P01LogP3 = N3.frac (908956269143313146678876471132053749711047121895054816053890809) (123027112344231388705549459206780708003290782545651379220357601609179008761) := rfl
  have hBridge3 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt4 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge8 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge10 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge9.trans hBridge8
  have hInt11 : (123027112344231388705549459206780708003290782545651379220357601609179008761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (611882135875973142599340618770627835588100073916999494813845938225820872459409033254209399076680481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908956269143313146678876471132053749711047121895054816053890809 : Int) * (968681479580513208169 : Int) * (611882135875973142599340618770627835588100073916999494813845938225820872459409033254209399076680481 : Int) = (880489103667727761770747734126847678458910986170501103472788166770184829327412818721 : Int) * 123027112344231388705549459206780708003290782545651379220357601609179008761 * 4973555212479663222556521 := rfl
  have hBridge15 : (q11EdgeS001G026082P01LogP3 * (q11EdgeS001G026082P01LogY ^ 2)) = N3.frac (880489103667727761770747734126847678458910986170501103472788166770184829327412818721) (611882135875973142599340618770627835588100073916999494813845938225820872459409033254209399076680481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (611882135875973142599340618770627835588100073916999494813845938225820872459409033254209399076680481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (611882135875973142599340618770627835588100073916999494813845938225820872459409033254209399076680481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (880489103667727761770747734126847678458910986170501103472788166770184829327412818721 : Int) * 611882135875973142599340618770627835588100073916999494813845938225820872459409033254209399076680481 = (880489103667727761770747734126847678458910986170501103472788166770184829327412818721 : Int) * 611882135875973142599340618770627835588100073916999494813845938225820872459409033254209399076680481 := rfl
  have hBridge19 : (q11EdgeS001G026082P01LogP3 * (q11EdgeS001G026082P01LogY ^ 2)) = q11EdgeS001G026082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P01LogY ^ 2) 3 q11EdgeS001G026082P01LogP3 q11EdgeS001G026082P01LogP4 q11EdgeS001G026082P01LogP3_exact hBridge19
theorem q11EdgeS001G026082P01LogP5_exact : (q11EdgeS001G026082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P01LogP5 := by
  have hBridge1 : q11EdgeS001G026082P01LogP5 = N3.frac (852913487695374407169447441605936102213258126629961725510989664847984179459341018692167302251382933331849) (3043229586309135766066006090354458729768994874887401012835561615319205541993187614447457736585814193955687225564523079966601) := rfl
  have hBridge2 : q11EdgeS001G026082P01LogP4 = N3.frac (880489103667727761770747734126847678458910986170501103472788166770184829327412818721) (611882135875973142599340618770627835588100073916999494813845938225820872459409033254209399076680481) := rfl
  have hBridge3 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt4 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge8 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge10 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge9.trans hBridge8
  have hInt11 : (611882135875973142599340618770627835588100073916999494813845938225820872459409033254209399076680481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3043229586309135766066006090354458729768994874887401012835561615319205541993187614447457736585814193955687225564523079966601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (880489103667727761770747734126847678458910986170501103472788166770184829327412818721 : Int) * (968681479580513208169 : Int) * (3043229586309135766066006090354458729768994874887401012835561615319205541993187614447457736585814193955687225564523079966601 : Int) = (852913487695374407169447441605936102213258126629961725510989664847984179459341018692167302251382933331849 : Int) * 611882135875973142599340618770627835588100073916999494813845938225820872459409033254209399076680481 * 4973555212479663222556521 := rfl
  have hBridge15 : (q11EdgeS001G026082P01LogP4 * (q11EdgeS001G026082P01LogY ^ 2)) = N3.frac (852913487695374407169447441605936102213258126629961725510989664847984179459341018692167302251382933331849) (3043229586309135766066006090354458729768994874887401012835561615319205541993187614447457736585814193955687225564523079966601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3043229586309135766066006090354458729768994874887401012835561615319205541993187614447457736585814193955687225564523079966601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3043229586309135766066006090354458729768994874887401012835561615319205541993187614447457736585814193955687225564523079966601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (852913487695374407169447441605936102213258126629961725510989664847984179459341018692167302251382933331849 : Int) * 3043229586309135766066006090354458729768994874887401012835561615319205541993187614447457736585814193955687225564523079966601 = (852913487695374407169447441605936102213258126629961725510989664847984179459341018692167302251382933331849 : Int) * 3043229586309135766066006090354458729768994874887401012835561615319205541993187614447457736585814193955687225564523079966601 := rfl
  have hBridge19 : (q11EdgeS001G026082P01LogP4 * (q11EdgeS001G026082P01LogY ^ 2)) = q11EdgeS001G026082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P01LogY ^ 2) 4 q11EdgeS001G026082P01LogP4 q11EdgeS001G026082P01LogP5 q11EdgeS001G026082P01LogP4_exact hBridge19
theorem q11EdgeS001G026082P01LogP6_exact : (q11EdgeS001G026082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P01LogP6 := by
  have hBridge1 : q11EdgeS001G026082P01LogP6 = N3.frac (826201499214931127228301254635156727397125311682918186477447432892723206334381260062594354715916286916886090270076507294674481) (15135670371760131342881585648895166434519346587794698344662134824607953906727297402800768186578051361631379640536845167535114109362949437034514755121) := rfl
  have hBridge2 : q11EdgeS001G026082P01LogP5 = N3.frac (852913487695374407169447441605936102213258126629961725510989664847984179459341018692167302251382933331849) (3043229586309135766066006090354458729768994874887401012835561615319205541993187614447457736585814193955687225564523079966601) := rfl
  have hBridge3 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hInt4 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge8 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge10 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge9.trans hBridge8
  have hInt11 : (3043229586309135766066006090354458729768994874887401012835561615319205541993187614447457736585814193955687225564523079966601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15135670371760131342881585648895166434519346587794698344662134824607953906727297402800768186578051361631379640536845167535114109362949437034514755121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (852913487695374407169447441605936102213258126629961725510989664847984179459341018692167302251382933331849 : Int) * (968681479580513208169 : Int) * (15135670371760131342881585648895166434519346587794698344662134824607953906727297402800768186578051361631379640536845167535114109362949437034514755121 : Int) = (826201499214931127228301254635156727397125311682918186477447432892723206334381260062594354715916286916886090270076507294674481 : Int) * 3043229586309135766066006090354458729768994874887401012835561615319205541993187614447457736585814193955687225564523079966601 * 4973555212479663222556521 := rfl
  have hBridge15 : (q11EdgeS001G026082P01LogP5 * (q11EdgeS001G026082P01LogY ^ 2)) = N3.frac (826201499214931127228301254635156727397125311682918186477447432892723206334381260062594354715916286916886090270076507294674481) (15135670371760131342881585648895166434519346587794698344662134824607953906727297402800768186578051361631379640536845167535114109362949437034514755121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15135670371760131342881585648895166434519346587794698344662134824607953906727297402800768186578051361631379640536845167535114109362949437034514755121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15135670371760131342881585648895166434519346587794698344662134824607953906727297402800768186578051361631379640536845167535114109362949437034514755121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (826201499214931127228301254635156727397125311682918186477447432892723206334381260062594354715916286916886090270076507294674481 : Int) * 15135670371760131342881585648895166434519346587794698344662134824607953906727297402800768186578051361631379640536845167535114109362949437034514755121 = (826201499214931127228301254635156727397125311682918186477447432892723206334381260062594354715916286916886090270076507294674481 : Int) * 15135670371760131342881585648895166434519346587794698344662134824607953906727297402800768186578051361631379640536845167535114109362949437034514755121 := rfl
  have hBridge19 : (q11EdgeS001G026082P01LogP5 * (q11EdgeS001G026082P01LogY ^ 2)) = q11EdgeS001G026082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P01LogY ^ 2) 5 q11EdgeS001G026082P01LogP5 q11EdgeS001G026082P01LogP6 q11EdgeS001G026082P01LogP5_exact hBridge19
def q11EdgeS001G026082P01LogPositive : QI := ⟨((1554938052755 : Rat) / 1099511627776), ((1554938052757 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082P01LogPositive_exact : logPos q11EdgeS001G026082P01LogArgument q11EdgeS001G026082P01LogK = q11EdgeS001G026082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082P01LogArgument q11EdgeS001G026082P01LogK q11EdgeS001G026082P01LogDown q11EdgeS001G026082P01LogUp q11EdgeS001G026082P01LogY q11EdgeS001G026082P01LogH0 q11EdgeS001G026082P01LogP6 q11EdgeS001G026082P01LogPositive
    q11EdgeS001G026082P01LogDown_exact q11EdgeS001G026082P01LogUp_exact q11EdgeS001G026082P01LogY_exact q11EdgeS001G026082P01LogH0_exact q11EdgeS001G026082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P01LogDown = N3.frac (1130635276013) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082P01LogUp = N3.frac (565317638007) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G026082P01LogY = N3.frac (31123648237) (2230146903789) := rfl
  have hBridge7 : q11EdgeS001G026082P01LogH0 = N3.frac (15217135911824652615627088632565281200918337768872778935398358671927114090344602381561933463146990724495360271191804008249116) (15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005) := rfl
  have hBridge8 : q11EdgeS001G026082P01LogP6 = N3.frac (826201499214931127228301254635156727397125311682918186477447432892723206334381260062594354715916286916886090270076507294674481) (15135670371760131342881585648895166434519346587794698344662134824607953906727297402800768186578051361631379640536845167535114109362949437034514755121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1130635276013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130635276012 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2230146903789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2230146903788 rfl
  have hInt15 : (0 : Int) * 2230146903789 ≤ (31123648237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31123648237 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G026082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31123648237 : Int) * (15217135911824652615627088632565281200918337768872778935398358671927114090344602381561933463146990724495360271191804008249116 : Int) * (33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945 : Int) = (473612785294250736833499475768383155036371266081147779590001862772217985850451642635366071736586142334295372419158632710192132650208492 : Int) * 2230146903789 * 15216147931545678830330030451772293648844974374437005064177808076596027709965938072237288682929070969778436127822615399833005 := rfl
  have hBridge21 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogH0) = N3.frac (473612785294250736833499475768383155036371266081147779590001862772217985850451642635366071736586142334295372419158632710192132650208492) (33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (473612785294250736833499475768383155036371266081147779590001862772217985850451642635366071736586142334295372419158632710192132650208492 : Int) * (33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945 : Int) = (947225570588501473666998951536766310072742532162295559180003725544435971700903285270732143473172284668590744838317265420384265300416984 : Int) * 1 * 33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogH0)) = N3.frac (947225570588501473666998951536766310072742532162295559180003725544435971700903285270732143473172284668590744838317265420384265300416984) (33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15135670371760131342881585648895166434519346587794698344662134824607953906727297402800768186578051361631379640536845167535114109362949437034514755121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33754768416351759496519342960146371872591159403189728570937503554406300970870308800823914348127773511127236857287657044152521711932590022235483691061133682053469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31123648237 : Int) * (826201499214931127228301254635156727397125311682918186477447432892723206334381260062594354715916286916886090270076507294674481 : Int) * (33754768416351759496519342960146371872591159403189728570937503554406300970870308800823914348127773511127236857287657044152521711932590022235483691061133682053469 : Int) = (25714404834447548062035541040330383756872228805828132117574044035011780430958052537233003297800180579140327928964089540117013050064539997 : Int) * 2230146903789 * 15135670371760131342881585648895166434519346587794698344662134824607953906727297402800768186578051361631379640536845167535114109362949437034514755121 := rfl
  have hBridge31 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogP6) = N3.frac (25714404834447548062035541040330383756872228805828132117574044035011780430958052537233003297800180579140327928964089540117013050064539997) (33754768416351759496519342960146371872591159403189728570937503554406300970870308800823914348127773511127236857287657044152521711932590022235483691061133682053469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2230146903789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (31123648237 : Int) * (31123648237 : Int) * (4973555212479663222556521 : Int) = (968681479580513208169 : Int) * 2230146903789 * 2230146903789 := rfl
  have hBridge36 : (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) = N3.frac (968681479580513208169) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G026082P01LogY ^ 2) = (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogY) := pow_two q11EdgeS001G026082P01LogY
  have hBridge38 : (q11EdgeS001G026082P01LogY ^ 2) = N3.frac (968681479580513208169) (4973555212479663222556521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4973555212479663222556521 - (968681479580513208169 : Int) * 1) * (4973555212479663222556521 : Int) = (4972586531000082709348352 : Int) * 1 * 4973555212479663222556521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G026082P01LogY ^ 2)) = N3.frac (4972586531000082709348352) (4973555212479663222556521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33754768416351759496519342960146371872591159403189728570937503554406300970870308800823914348127773511127236857287657044152521711932590022235483691061133682053469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4973555212479663222556521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33748194121382558348025738079852991623715070802473543061103860938616141059547863582552803097453310361940826637683935653224824885824630932696136483143588698390528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4972586531000082709348352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (25714404834447548062035541040330383756872228805828132117574044035011780430958052537233003297800180579140327928964089540117013050064539997 : Int) * 4973555212479663222556521 * (33748194121382558348025738079852991623715070802473543061103860938616141059547863582552803097453310361940826637683935653224824885824630932696136483143588698390528 : Int) = (25714404834447548062035541040330383756872228805828132117574044035011780430958052537233003297800180579140327928964089540117013050064539997 : Int) * 33754768416351759496519342960146371872591159403189728570937503554406300970870308800823914348127773511127236857287657044152521711932590022235483691061133682053469 * (4972586531000082709348352 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogP6) / ((1 : Rat) - (q11EdgeS001G026082P01LogY ^ 2))) = N3.frac (25714404834447548062035541040330383756872228805828132117574044035011780430958052537233003297800180579140327928964089540117013050064539997) (33748194121382558348025738079852991623715070802473543061103860938616141059547863582552803097453310361940826637683935653224824885824630932696136483143588698390528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33748194121382558348025738079852991623715070802473543061103860938616141059547863582552803097453310361940826637683935653224824885824630932696136483143588698390528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16874097060691279174012869039926495811857535401236771530551930469308070529773931791276401548726655180970413318841967826612412442912315466348068241571794349195264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (25714404834447548062035541040330383756872228805828132117574044035011780430958052537233003297800180579140327928964089540117013050064539997 : Int) * (16874097060691279174012869039926495811857535401236771530551930469308070529773931791276401548726655180970413318841967826612412442912315466348068241571794349195264 : Int) = (25714404834447548062035541040330383756872228805828132117574044035011780430958052537233003297800180579140327928964089540117013050064539997 : Int) * 1 * 33748194121382558348025738079852991623715070802473543061103860938616141059547863582552803097453310361940826637683935653224824885824630932696136483143588698390528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogP6) / ((1 : Rat) - (q11EdgeS001G026082P01LogY ^ 2)))) = N3.frac (25714404834447548062035541040330383756872228805828132117574044035011780430958052537233003297800180579140327928964089540117013050064539997) (16874097060691279174012869039926495811857535401236771530551930469308070529773931791276401548726655180970413318841967826612412442912315466348068241571794349195264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G026082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G026082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G026082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G026082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((565317638007 : Int) * 1099511627776 - (1130635276013 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G026082P01LogUp - q11EdgeS001G026082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1130635276013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1130635276013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1130635276013 : Int) = (1 : Int) * 1099511627776 * (1130635276013 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G026082P01LogUp - q11EdgeS001G026082P01LogDown) / q11EdgeS001G026082P01LogDown) = N3.frac (1) (1130635276013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16874097060691279174012869039926495811857535401236771530551930469308070529773931791276401548726655180970413318841967826612412442912315466348068241571794349195264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28123495101152131956688115066544159686429225668727952550919884115513450882956552985460669247877758634950688864736613044354020738187192443913447069286323915325440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((947225570588501473666998951536766310072742532162295559180003725544435971700903285270732143473172284668590744838317265420384265300416984 : Int) * 16874097060691279174012869039926495811857535401236771530551930469308070529773931791276401548726655180970413318841967826612412442912315466348068241571794349195264 - (25714404834447548062035541040330383756872228805828132117574044035011780430958052537233003297800180579140327928964089540117013050064539997 : Int) * 33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945) * (28123495101152131956688115066544159686429225668727952550919884115513450882956552985460669247877758634950688864736613044354020738187192443913447069286323915325440 : Int) = (785026852354541752639933124648088769742132977236856220648430637625204812518373634831030332827153500045940735458492561851525200454419612172093627607293311301733 : Int) * 33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945 * 16874097060691279174012869039926495811857535401236771530551930469308070529773931791276401548726655180970413318841967826612412442912315466348068241571794349195264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogP6) / ((1 : Rat) - (q11EdgeS001G026082P01LogY ^ 2))))) = N3.frac (785026852354541752639933124648088769742132977236856220648430637625204812518373634831030332827153500045940735458492561851525200454419612172093627607293311301733) (28123495101152131956688115066544159686429225668727952550919884115513450882956552985460669247877758634950688864736613044354020738187192443913447069286323915325440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G026082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (28123495101152131956688115066544159686429225668727952550919884115513450882956552985460669247877758634950688864736613044354020738187192443913447069286323915325440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2682065496554578014057933336882034271853373114464564566699970637847275818153052614732806134021545279975003134225522331653024743860930675879807192734367744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((785026852354541752639933124648088769742132977236856220648430637625204812518373634831030332827153500045940735458492561851525200454419612172093627607293311301733 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 28123495101152131956688115066544159686429225668727952550919884115513450882956552985460669247877758634950688864736613044354020738187192443913447069286323915325440) * (2682065496554578014057933336882034271853373114464564566699970637847275818153052614732806134021545279975003134225522331653024743860930675879807192734367744000000000000000000000 : Int) = (3792998268705807697179475765589061975572917474936045278762003237024168795945738641031398385945185790414142231525180450873032807901876649443478209425423856297271061018484193621 : Int) * 28123495101152131956688115066544159686429225668727952550919884115513450882956552985460669247877758634950688864736613044354020738187192443913447069286323915325440 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogP6) / ((1 : Rat) - (q11EdgeS001G026082P01LogY ^ 2))))) + ((q11EdgeS001G026082P01LogK : Rat) * L2.lo)) = N3.frac (3792998268705807697179475765589061975572917474936045278762003237024168795945738641031398385945185790414142231525180450873032807901876649443478209425423856297271061018484193621) (2682065496554578014057933336882034271853373114464564566699970637847275818153052614732806134021545279975003134225522331653024743860930675879807192734367744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16874097060691279174012869039926495811857535401236771530551930469308070529773931791276401548726655180970413318841967826612412442912315466348068241571794349195264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (84370485303456395870064345199632479059287677006183857652759652346540352648869658956382007743633275904852066594209839133062062214561577331740341207858971745976320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((947225570588501473666998951536766310072742532162295559180003725544435971700903285270732143473172284668590744838317265420384265300416984 : Int) * 16874097060691279174012869039926495811857535401236771530551930469308070529773931791276401548726655180970413318841967826612412442912315466348068241571794349195264 + (25714404834447548062035541040330383756872228805828132117574044035011780430958052537233003297800180579140327928964089540117013050064539997 : Int) * 33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945) * (84370485303456395870064345199632479059287677006183857652759652346540352648869658956382007743633275904852066594209839133062062214561577331740341207858971745976320 : Int) = (2355080557063625257920056517992610784707019287120971965782860635163672718876296644933441116285770080663194536408455687360367004642548477411682052952380579305169 : Int) * 33934245197131992364482720477046065568626528817203733993902251918985308551916984890452904776346437362749622921802103972149726368401755945 * 16874097060691279174012869039926495811857535401236771530551930469308070529773931791276401548726655180970413318841967826612412442912315466348068241571794349195264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogP6) / ((1 : Rat) - (q11EdgeS001G026082P01LogY ^ 2))))) = N3.frac (2355080557063625257920056517992610784707019287120971965782860635163672718876296644933441116285770080663194536408455687360367004642548477411682052952380579305169) (84370485303456395870064345199632479059287677006183857652759652346540352648869658956382007743633275904852066594209839133062062214561577331740341207858971745976320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (84370485303456395870064345199632479059287677006183857652759652346540352648869658956382007743633275904852066594209839133062062214561577331740341207858971745976320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1130635276013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (84370485303456395870064345199632479059287677006183857652759652346540352648869658956382007743633275904852066594209839133062062214561577331740341207858971745976320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2355080557063625257920056517992610784707019287120971965782860635163672718876296644933441116285770080663194536408455687360367004642548477411682052952380579305169 : Int) * 1130635276013 + (1 : Int) * 84370485303456395870064345199632479059287677006183857652759652346540352648869658956382007743633275904852066594209839133062062214561577331740341207858971745976320) * (84370485303456395870064345199632479059287677006183857652759652346540352648869658956382007743633275904852066594209839133062062214561577331740341207858971745976320 : Int) = (2355080557138247452268153531855407582866902740715965929255701134196194260207647757501736831210017821408210929542086212332128669638068359430310860413627849561809 : Int) * 84370485303456395870064345199632479059287677006183857652759652346540352648869658956382007743633275904852066594209839133062062214561577331740341207858971745976320 * 1130635276013 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogP6) / ((1 : Rat) - (q11EdgeS001G026082P01LogY ^ 2))))) + ((q11EdgeS001G026082P01LogUp - q11EdgeS001G026082P01LogDown) / q11EdgeS001G026082P01LogDown)) = N3.frac (2355080557138247452268153531855407582866902740715965929255701134196194260207647757501736831210017821408210929542086212332128669638068359430310860413627849561809) (84370485303456395870064345199632479059287677006183857652759652346540352648869658956382007743633275904852066594209839133062062214561577331740341207858971745976320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G026082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (84370485303456395870064345199632479059287677006183857652759652346540352648869658956382007743633275904852066594209839133062062214561577331740341207858971745976320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8046196489663734042173800010646102815560119343393693700099911913541827454459157844198418402064635839925009402676566994959074231582792027639421578203103232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2355080557138247452268153531855407582866902740715965929255701134196194260207647757501736831210017821408210929542086212332128669638068359430310860413627849561809 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 84370485303456395870064345199632479059287677006183857652759652346540352648869658956382007743633275904852066594209839133062062214561577331740341207858971745976320) * (8046196489663734042173800010646102815560119343393693700099911913541827454459157844198418402064635839925009402676566994959074231582792027639421578203103232000000000000000000000 : Int) = (11378994806124539618572909788119081646760087769065935197079026581126078807762719287438003001809317655588354194218283040259026974565389202898549300176150172857581108548284568577 : Int) * 84370485303456395870064345199632479059287677006183857652759652346540352648869658956382007743633275904852066594209839133062062214561577331740341207858971745976320 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogP6) / ((1 : Rat) - (q11EdgeS001G026082P01LogY ^ 2))))) + ((q11EdgeS001G026082P01LogUp - q11EdgeS001G026082P01LogDown) / q11EdgeS001G026082P01LogDown)) + ((q11EdgeS001G026082P01LogK : Rat) * L2.hi)) = N3.frac (11378994806124539618572909788119081646760087769065935197079026581126078807762719287438003001809317655588354194218283040259026974565389202898549300176150172857581108548284568577) (8046196489663734042173800010646102815560119343393693700099911913541827454459157844198418402064635839925009402676566994959074231582792027639421578203103232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2682065496554578014057933336882034271853373114464564566699970637847275818153052614732806134021545279975003134225522331653024743860930675879807192734367744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1554938052755 : Int) * 2682065496554578014057933336882034271853373114464564566699970637847275818153052614732806134021545279975003134225522331653024743860930675879807192734367744000000000000000000000 ≤ (3792998268705807697179475765589061975572917474936045278762003237024168795945738641031398385945185790414142231525180450873032807901876649443478209425423856297271061018484193621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2324763230657604430223546444266547564247074154227201309106617323377969259404188203749133868606033547380631268220307393096124440170207857312846094713277727132176152352465616896 rfl
  have hInt114 : (3792998268705807697179475765589061975572917474936045278762003237024168795945738641031398385945185790414142231525180450873032807901876649443478209425423856297271061018484193621 : Int) * 1099511627776 < ((1554938052755 : Int)+1) * 2682065496554578014057933336882034271853373114464564566699970637847275818153052614732806134021545279975003134225522331653024743860930675879807192734367744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357302265896973583834386892615486707606298960237363257593353314469306558748864410983672265415511732594371866005214938556900303690722818566961098021090016867823847647534383103 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogP6) / ((1 : Rat) - (q11EdgeS001G026082P01LogY ^ 2))))) + ((q11EdgeS001G026082P01LogK : Rat) * L2.lo))) = N3.frac (1554938052755) 1099511627776 := root129_rdn_cert (1554938052755 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8046196489663734042173800010646102815560119343393693700099911913541827454459157844198418402064635839925009402676566994959074231582792027639421578203103232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1554938052757 : Int)-1) * 8046196489663734042173800010646102815560119343393693700099911913541827454459157844198418402064635839925009402676566994959074231582792027639421578203103232000000000000000000000 < (11378994806124539618572909788119081646760087769065935197079026581126078807762719287438003001809317655588354194218283040259026974565389202898549300176150172857581108548284568577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6752797426104833396591545288209750246755412888430203233652019812781701109577967400795185676564821410889455842455535912480001374595958312362807049132670689870914288559169994751 rfl
  have hInt118 : (11378994806124539618572909788119081646760087769065935197079026581126078807762719287438003001809317655588354194218283040259026974565389202898549300176150172857581108548284568577 : Int) * 1099511627776 ≤ (1554938052757 : Int) * 8046196489663734042173800010646102815560119343393693700099911913541827454459157844198418402064635839925009402676566994959074231582792027639421578203103232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1293399063558900645582254722436352568804706454963490466447892100760126344881190443403232725499814429035553560221031082479072856986833715276614529070432542129085711440830005248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogP6) / ((1 : Rat) - (q11EdgeS001G026082P01LogY ^ 2))))) + ((q11EdgeS001G026082P01LogUp - q11EdgeS001G026082P01LogDown) / q11EdgeS001G026082P01LogDown)) + ((q11EdgeS001G026082P01LogK : Rat) * L2.hi))) = N3.frac (1554938052757) 1099511627776 := root129_rup_cert (1554938052757 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G026082P01LogPositive.lo = N3.frac (1554938052755) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G026082P01LogPositive.hi = N3.frac (1554938052757) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1554938052755 : Int) * 1099511627776 = (1554938052755 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogP6) / ((1 : Rat) - (q11EdgeS001G026082P01LogY ^ 2))))) + ((q11EdgeS001G026082P01LogK : Rat) * L2.lo))) = q11EdgeS001G026082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1554938052757 : Int) * 1099511627776 = (1554938052757 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P01LogY * q11EdgeS001G026082P01LogP6) / ((1 : Rat) - (q11EdgeS001G026082P01LogY ^ 2))))) + ((q11EdgeS001G026082P01LogUp - q11EdgeS001G026082P01LogDown) / q11EdgeS001G026082P01LogDown)) + ((q11EdgeS001G026082P01LogK : Rat) * L2.hi))) = q11EdgeS001G026082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G026082P01LogValue : QI := ⟨((1554938052755 : Rat) / 1099511627776), ((1554938052757 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082P01LogValue_exact : logI q11EdgeS001G026082P01LogArgument = q11EdgeS001G026082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082P01LogArgument q11EdgeS001G026082P01LogK q11EdgeS001G026082P01LogPositive q11EdgeS001G026082P01LogValue q11EdgeS001G026082P01LogK_exact q11EdgeS001G026082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P01LogArgument = N3.frac (25841833533017562785808631316354423366999809) (6282617625549264494771067941021646006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6282617625549264494771067941021646006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6282617625549264494771067941021646006249999 rfl
  have hInt7 : (0 : Int) * 6282617625549264494771067941021646006250000 < (25841833533017562785808631316354423366999809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25841833533017562785808631316354423366999808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P01LogPositive.lo = N3.frac (1554938052755) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G026082P01LogPositive.hi = N3.frac (1554938052757) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G026082P01LogValue.lo = N3.frac (1554938052755) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G026082P01LogValue.hi = N3.frac (1554938052757) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1554938052755 : Int) * 1099511627776 = (1554938052755 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G026082P01LogPositive.lo = q11EdgeS001G026082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1554938052757 : Int) * 1099511627776 = (1554938052757 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G026082P01LogPositive.hi = q11EdgeS001G026082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082P01AtanMagnitude : Rat := ((5075078303107972018303 : Rat) / 292256309325000000000)
def q11EdgeS001G026082P01AtanReduced : Rat := ((292256309325000000000 : Rat) / 5075078303107972018303)
def q11EdgeS001G026082P01AtanRatio : Rat := ((292256309325000000000 : Rat) / 5075078303107972018303)
def q11EdgeS001G026082P01AtanDown : Rat := ((31658547041 : Rat) / 549755813888)
def q11EdgeS001G026082P01AtanUp : Rat := ((63317094083 : Rat) / 1099511627776)
def q11EdgeS001G026082P01AtanIndex : Nat := 0
theorem q11EdgeS001G026082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082P01AtanArgument = q11EdgeS001G026082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082P01AtanArgument = N3.frac (5075078303107972018303) (292256309325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (292256309325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292256309324999999999 rfl
  have hInt5 : (0 : Int) * 292256309325000000000 ≤ (5075078303107972018303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5075078303107972018303 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082P01AtanMagnitude = N3.frac (5075078303107972018303) (292256309325000000000) := rfl
  have hInt8 : (292256309325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (292256309325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5075078303107972018303 : Int) * 292256309325000000000 = (5075078303107972018303 : Int) * 292256309325000000000 := rfl
  have hBridge11 : q11EdgeS001G026082P01AtanArgument = q11EdgeS001G026082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082P01AtanMagnitude = q11EdgeS001G026082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G026082P01AtanMagnitude = N3.frac (5075078303107972018303) (292256309325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (292256309325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292256309324999999999 rfl
  have hInt5 : (1 : Int) * 292256309325000000000 < (5075078303107972018303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4782821993782972018302 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (292256309325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5075078303107972018303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5075078303107972018303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 292256309325000000000 * (5075078303107972018303 : Int) = (292256309325000000000 : Int) * 1 * (5075078303107972018303 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082P01AtanMagnitude) = N3.frac (292256309325000000000) (5075078303107972018303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082P01AtanReduced = N3.frac (292256309325000000000) (5075078303107972018303) := rfl
  have hInt14 : (5075078303107972018303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5075078303107972018303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (292256309325000000000 : Int) * 5075078303107972018303 = (292256309325000000000 : Int) * 5075078303107972018303 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082P01AtanMagnitude) = q11EdgeS001G026082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082P01AtanIndex_exact : atIdx q11EdgeS001G026082P01AtanReduced = q11EdgeS001G026082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G026082P01AtanReduced = N3.frac (292256309325000000000) (5075078303107972018303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5075078303107972018303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5075078303107972018302 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (292256309325000000000 : Int) * 8 < (1 : Int) * 5075078303107972018303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2737027828507972018302 rfl
  have hBridge13 : q11EdgeS001G026082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082P01AtanIndex]
theorem q11EdgeS001G026082P01AtanRatio_exact : (q11EdgeS001G026082P01AtanReduced - (q11EdgeS001G026082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082P01AtanReduced * ((q11EdgeS001G026082P01AtanIndex : Rat) / 4)) = q11EdgeS001G026082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G026082P01AtanReduced = N3.frac (292256309325000000000) (5075078303107972018303) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5075078303107972018303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5075078303107972018303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((292256309325000000000 : Int) * 1 - (0 : Int) * 5075078303107972018303) * (5075078303107972018303 : Int) = (292256309325000000000 : Int) * 5075078303107972018303 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082P01AtanReduced - ((q11EdgeS001G026082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (292256309325000000000) (5075078303107972018303) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5075078303107972018303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (292256309325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5075078303107972018303 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082P01AtanReduced * ((q11EdgeS001G026082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082P01AtanReduced * ((q11EdgeS001G026082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5075078303107972018303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5075078303107972018303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (292256309325000000000 : Int) * 1 * (5075078303107972018303 : Int) = (292256309325000000000 : Int) * 5075078303107972018303 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P01AtanReduced - ((q11EdgeS001G026082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P01AtanReduced * ((q11EdgeS001G026082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (292256309325000000000) (5075078303107972018303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082P01AtanRatio = N3.frac (292256309325000000000) (5075078303107972018303) := rfl
  have hInt35 : (5075078303107972018303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5075078303107972018303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (292256309325000000000 : Int) * 5075078303107972018303 = (292256309325000000000 : Int) * 5075078303107972018303 := rfl
  have hBridge38 : ((q11EdgeS001G026082P01AtanReduced - ((q11EdgeS001G026082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P01AtanReduced * ((q11EdgeS001G026082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082P01AtanDown_exact : rdn q11EdgeS001G026082P01AtanRatio = q11EdgeS001G026082P01AtanDown := by
  have hBridge1 : q11EdgeS001G026082P01AtanRatio = N3.frac (292256309325000000000) (5075078303107972018303) := rfl
  have hInt2 : 0 < (5075078303107972018303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63317094082 : Int) * 5075078303107972018303 ≤ (292256309325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2332540524085523017154 rfl
  have hInt4 : (292256309325000000000 : Int) * 1099511627776 < ((63317094082 : Int)+1) * 5075078303107972018303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2742537779022449001148 rfl
  have hBridge5 : (rdn q11EdgeS001G026082P01AtanRatio) = N3.frac (63317094082) 1099511627776 := root129_rdn_cert (63317094082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63317094082 : Int) * 549755813888 = (31658547041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082P01AtanRatio) = q11EdgeS001G026082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082P01AtanUp_exact : rup q11EdgeS001G026082P01AtanRatio = q11EdgeS001G026082P01AtanUp := by
  have hBridge1 : q11EdgeS001G026082P01AtanRatio = N3.frac (292256309325000000000) (5075078303107972018303) := rfl
  have hInt2 : 0 < (5075078303107972018303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63317094083 : Int)-1) * 5075078303107972018303 < (292256309325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2332540524085523017153 rfl
  have hInt4 : (292256309325000000000 : Int) * 1099511627776 ≤ (63317094083 : Int) * 5075078303107972018303 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2742537779022449001149 rfl
  have hBridge5 : (rup q11EdgeS001G026082P01AtanRatio) = N3.frac (63317094083) 1099511627776 := root129_rup_cert (63317094083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P01AtanUp = N3.frac (63317094083) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63317094083 : Int) * 1099511627776 = (63317094083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082P01AtanRatio) = q11EdgeS001G026082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082P01AtanH0 : Rat := ((793468116367256472800704887415528314903499820187258468220968707191776074155554721569209278191951944037675093878350492847 : Rat) / (315 * 2 ^ 390))
def q11EdgeS001G026082P01AtanH1 : Rat := ((874349374159558073504839390153099420488125114837214384755768168749480693527582198583176143613073 : Rat) / (315 * 2 ^ 312))
def q11EdgeS001G026082P01AtanH2 : Rat := ((1735130898778720058305659593030682953063886693947325079416032588677440047 : Rat) / (315 * 2 ^ 234))
def q11EdgeS001G026082P01AtanH3 : Rat := ((819980015125468067299432665170229781470192888989 : Rat) / (63 * 2 ^ 156))
def q11EdgeS001G026082P01AtanH4 : Rat := ((301411421048500485612805 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G026082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P01AtanP1 : Rat := ((1002263600747209855681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G026082P01AtanP2 : Rat := ((1004532325382762480378961591626820847973761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G026082P01AtanP3 : Rat := ((1006806185505095355405700695134692804713353269222915998084786241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G026082P01AtanP4 : Rat := ((1009085192738900193822197453831036714962377605149262803607675565082046799539344485121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G026082P01AtanP5 : Rat := ((1011369358735182369537201062928075736921741047441929178578128961438399225803608057305401425608605661822401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G026082P01AtanP6 : Rat := ((1013658695171320480929586606293227346151004371145250580717096089909097804350529804188294040023871078569280081065555742662910081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G026082P01AtanH6_exact : hsum (-q11EdgeS001G026082P01AtanDown ^ 2) 6 0 = q11EdgeS001G026082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge8 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (-1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082P01AtanH5_exact : hsum (-q11EdgeS001G026082P01AtanDown ^ 2) 5 1 = q11EdgeS001G026082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge8 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (-1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1002263600747209855681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH6)) = q11EdgeS001G026082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P01AtanDown ^ 2) 5 0 q11EdgeS001G026082P01AtanH6 q11EdgeS001G026082P01AtanH5 q11EdgeS001G026082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_35bc5269093d8c34 : q11EdgeS001G026082P01AtanH4 = N3.frac (301411421048500485612805) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanH4_exact : hsum (-q11EdgeS001G026082P01AtanDown ^ 2) 4 2 = q11EdgeS001G026082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge8 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (-1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P01AtanH4 = N3.frac (301411421048500485612805) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_35bc5269093d8c34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1002263600747209855681 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-91114872795200895971 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH5) = N3.frac (-91114872795200895971) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-91114872795200895971 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301411421048500485612805 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH5)) = N3.frac (301411421048500485612805) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301411421048500485612805 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301411421048500485612805 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH5)) = q11EdgeS001G026082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P01AtanDown ^ 2) 4 1 q11EdgeS001G026082P01AtanH5 q11EdgeS001G026082P01AtanH4 q11EdgeS001G026082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_13eb2123d52b34e1 : q11EdgeS001G026082P01AtanH3 = N3.frac (819980015125468067299432665170229781470192888989) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanH3_exact : hsum (-q11EdgeS001G026082P01AtanDown ^ 2) 3 3 = q11EdgeS001G026082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge8 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (-1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P01AtanH3 = N3.frac (819980015125468067299432665170229781470192888989) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_13eb2123d52b34e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P01AtanH4 = N3.frac (301411421048500485612805) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_35bc5269093d8c34
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1002263600747209855681 : Int) * (301411421048500485612805 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-302093696166403455734293318954202440895595205 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH4) = N3.frac (-302093696166403455734293318954202440895595205) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-302093696166403455734293318954202440895595205 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (819980015125468067299432665170229781470192888989 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH4)) = N3.frac (819980015125468067299432665170229781470192888989) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (819980015125468067299432665170229781470192888989 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (819980015125468067299432665170229781470192888989 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH4)) = q11EdgeS001G026082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P01AtanDown ^ 2) 3 2 q11EdgeS001G026082P01AtanH4 q11EdgeS001G026082P01AtanH3 q11EdgeS001G026082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_64a7b01434429348 : q11EdgeS001G026082P01AtanH2 = N3.frac (1735130898778720058305659593030682953063886693947325079416032588677440047) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanH2_exact : hsum (-q11EdgeS001G026082P01AtanDown ^ 2) 2 4 = q11EdgeS001G026082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge8 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (-1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P01AtanH2 = N3.frac (1735130898778720058305659593030682953063886693947325079416032588677440047) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_64a7b01434429348
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P01AtanH3 = N3.frac (819980015125468067299432665170229781470192888989) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_13eb2123d52b34e1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1002263600747209855681 : Int) * (819980015125468067299432665170229781470192888989 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-821836122500403225579776852625492190758553407922466496984703143996509 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH3) = N3.frac (-821836122500403225579776852625492190758553407922466496984703143996509) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-821836122500403225579776852625492190758553407922466496984703143996509 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1735130898778720058305659593030682953063886693947325079416032588677440047 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH3)) = N3.frac (1735130898778720058305659593030682953063886693947325079416032588677440047) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1735130898778720058305659593030682953063886693947325079416032588677440047 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1735130898778720058305659593030682953063886693947325079416032588677440047 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH3)) = q11EdgeS001G026082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P01AtanDown ^ 2) 2 3 q11EdgeS001G026082P01AtanH3 q11EdgeS001G026082P01AtanH2 q11EdgeS001G026082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e245ef9396659b7b : q11EdgeS001G026082P01AtanH1 = N3.frac (874349374159558073504839390153099420488125114837214384755768168749480693527582198583176143613073) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanH1_exact : hsum (-q11EdgeS001G026082P01AtanDown ^ 2) 1 5 = q11EdgeS001G026082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge8 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (-1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P01AtanH1 = N3.frac (874349374159558073504839390153099420488125114837214384755768168749480693527582198583176143613073) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e245ef9396659b7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P01AtanH2 = N3.frac (1735130898778720058305659593030682953063886693947325079416032588677440047) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_64a7b01434429348
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1002263600747209855681 : Int) * (1735130898778720058305659593030682953063886693947325079416032588677440047 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-1739058542377702477493731518005939016890411910631477917823115708851615874633652012179399857007 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH2) = N3.frac (-1739058542377702477493731518005939016890411910631477917823115708851615874633652012179399857007) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-1739058542377702477493731518005939016890411910631477917823115708851615874633652012179399857007 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (874349374159558073504839390153099420488125114837214384755768168749480693527582198583176143613073 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH2)) = N3.frac (874349374159558073504839390153099420488125114837214384755768168749480693527582198583176143613073) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (874349374159558073504839390153099420488125114837214384755768168749480693527582198583176143613073 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (874349374159558073504839390153099420488125114837214384755768168749480693527582198583176143613073 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH2)) = q11EdgeS001G026082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P01AtanDown ^ 2) 1 4 q11EdgeS001G026082P01AtanH2 q11EdgeS001G026082P01AtanH1 q11EdgeS001G026082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9ba6d90abb2e3fa8 : q11EdgeS001G026082P01AtanH0 = N3.frac (793468116367256472800704887415528314903499820187258468220968707191776074155554721569209278191951944037675093878350492847) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanH0_exact : hsum (-q11EdgeS001G026082P01AtanDown ^ 2) 0 6 = q11EdgeS001G026082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge8 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (-1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P01AtanH0 = N3.frac (793468116367256472800704887415528314903499820187258468220968707191776074155554721569209278191951944037675093878350492847) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9ba6d90abb2e3fa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P01AtanH1 = N3.frac (874349374159558073504839390153099420488125114837214384755768168749480693527582198583176143613073) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e245ef9396659b7b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1002263600747209855681 : Int) * (874349374159558073504839390153099420488125114837214384755768168749480693527582198583176143613073 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-876328552056228118840561003366939406907723505324936604868887837817676757829044356902329506527955280986526406234917713 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH1) = N3.frac (-876328552056228118840561003366939406907723505324936604868887837817676757829044356902329506527955280986526406234917713) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-876328552056228118840561003366939406907723505324936604868887837817676757829044356902329506527955280986526406234917713 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793468116367256472800704887415528314903499820187258468220968707191776074155554721569209278191951944037675093878350492847 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH1)) = N3.frac (793468116367256472800704887415528314903499820187258468220968707191776074155554721569209278191951944037675093878350492847) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793468116367256472800704887415528314903499820187258468220968707191776074155554721569209278191951944037675093878350492847 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793468116367256472800704887415528314903499820187258468220968707191776074155554721569209278191951944037675093878350492847 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P01AtanDown ^ 2)) * q11EdgeS001G026082P01AtanH1)) = q11EdgeS001G026082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P01AtanDown ^ 2) 0 5 q11EdgeS001G026082P01AtanH1 q11EdgeS001G026082P01AtanH0 q11EdgeS001G026082P01AtanH1_exact hBridge33
theorem q11EdgeS001G026082P01AtanP0_exact : (q11EdgeS001G026082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G026082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ab9a0bcf50973a7c : q11EdgeS001G026082P01AtanP1 = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanP1_exact : (q11EdgeS001G026082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G026082P01AtanP1 = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ab9a0bcf50973a7c
  have hBridge2 : q11EdgeS001G026082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge10 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1002263600747209855681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P01AtanP0 * (q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1002263600747209855681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1002263600747209855681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P01AtanP0 * (q11EdgeS001G026082P01AtanDown ^ 2)) = q11EdgeS001G026082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P01AtanDown ^ 2) 0 q11EdgeS001G026082P01AtanP0 q11EdgeS001G026082P01AtanP1 q11EdgeS001G026082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ea2678c877c02c59 : q11EdgeS001G026082P01AtanP2 = N3.frac (1004532325382762480378961591626820847973761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanP2_exact : (q11EdgeS001G026082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G026082P01AtanP2 = N3.frac (1004532325382762480378961591626820847973761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ea2678c877c02c59
  have hBridge2 : q11EdgeS001G026082P01AtanP1 = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ab9a0bcf50973a7c
  have hBridge3 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge10 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1002263600747209855681 : Int) * (1002263600747209855681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1004532325382762480378961591626820847973761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P01AtanP1 * (q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (1004532325382762480378961591626820847973761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1004532325382762480378961591626820847973761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1004532325382762480378961591626820847973761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P01AtanP1 * (q11EdgeS001G026082P01AtanDown ^ 2)) = q11EdgeS001G026082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P01AtanDown ^ 2) 1 q11EdgeS001G026082P01AtanP1 q11EdgeS001G026082P01AtanP2 q11EdgeS001G026082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ec113a7f444b716e : q11EdgeS001G026082P01AtanP3 = N3.frac (1006806185505095355405700695134692804713353269222915998084786241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanP3_exact : (q11EdgeS001G026082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G026082P01AtanP3 = N3.frac (1006806185505095355405700695134692804713353269222915998084786241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec113a7f444b716e
  have hBridge2 : q11EdgeS001G026082P01AtanP2 = N3.frac (1004532325382762480378961591626820847973761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ea2678c877c02c59
  have hBridge3 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge10 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1004532325382762480378961591626820847973761 : Int) * (1002263600747209855681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1006806185505095355405700695134692804713353269222915998084786241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P01AtanP2 * (q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (1006806185505095355405700695134692804713353269222915998084786241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1006806185505095355405700695134692804713353269222915998084786241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1006806185505095355405700695134692804713353269222915998084786241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P01AtanP2 * (q11EdgeS001G026082P01AtanDown ^ 2)) = q11EdgeS001G026082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P01AtanDown ^ 2) 2 q11EdgeS001G026082P01AtanP2 q11EdgeS001G026082P01AtanP3 q11EdgeS001G026082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_13c88444cf6c395f : q11EdgeS001G026082P01AtanP4 = N3.frac (1009085192738900193822197453831036714962377605149262803607675565082046799539344485121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanP4_exact : (q11EdgeS001G026082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G026082P01AtanP4 = N3.frac (1009085192738900193822197453831036714962377605149262803607675565082046799539344485121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_13c88444cf6c395f
  have hBridge2 : q11EdgeS001G026082P01AtanP3 = N3.frac (1006806185505095355405700695134692804713353269222915998084786241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec113a7f444b716e
  have hBridge3 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge10 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1006806185505095355405700695134692804713353269222915998084786241 : Int) * (1002263600747209855681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1009085192738900193822197453831036714962377605149262803607675565082046799539344485121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P01AtanP3 * (q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (1009085192738900193822197453831036714962377605149262803607675565082046799539344485121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1009085192738900193822197453831036714962377605149262803607675565082046799539344485121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1009085192738900193822197453831036714962377605149262803607675565082046799539344485121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P01AtanP3 * (q11EdgeS001G026082P01AtanDown ^ 2)) = q11EdgeS001G026082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P01AtanDown ^ 2) 3 q11EdgeS001G026082P01AtanP3 q11EdgeS001G026082P01AtanP4 q11EdgeS001G026082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c48cc416c2bb8b53 : q11EdgeS001G026082P01AtanP5 = N3.frac (1011369358735182369537201062928075736921741047441929178578128961438399225803608057305401425608605661822401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanP5_exact : (q11EdgeS001G026082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G026082P01AtanP5 = N3.frac (1011369358735182369537201062928075736921741047441929178578128961438399225803608057305401425608605661822401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c48cc416c2bb8b53
  have hBridge2 : q11EdgeS001G026082P01AtanP4 = N3.frac (1009085192738900193822197453831036714962377605149262803607675565082046799539344485121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_13c88444cf6c395f
  have hBridge3 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge10 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1009085192738900193822197453831036714962377605149262803607675565082046799539344485121 : Int) * (1002263600747209855681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1011369358735182369537201062928075736921741047441929178578128961438399225803608057305401425608605661822401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P01AtanP4 * (q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (1011369358735182369537201062928075736921741047441929178578128961438399225803608057305401425608605661822401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1011369358735182369537201062928075736921741047441929178578128961438399225803608057305401425608605661822401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1011369358735182369537201062928075736921741047441929178578128961438399225803608057305401425608605661822401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P01AtanP4 * (q11EdgeS001G026082P01AtanDown ^ 2)) = q11EdgeS001G026082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P01AtanDown ^ 2) 4 q11EdgeS001G026082P01AtanP4 q11EdgeS001G026082P01AtanP5 q11EdgeS001G026082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_57b3245e72793fcd : q11EdgeS001G026082P01AtanP6 = N3.frac (1013658695171320480929586606293227346151004371145250580717096089909097804350529804188294040023871078569280081065555742662910081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanP6_exact : (q11EdgeS001G026082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G026082P01AtanP6 = N3.frac (1013658695171320480929586606293227346151004371145250580717096089909097804350529804188294040023871078569280081065555742662910081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_57b3245e72793fcd
  have hBridge2 : q11EdgeS001G026082P01AtanP5 = N3.frac (1011369358735182369537201062928075736921741047441929178578128961438399225803608057305401425608605661822401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c48cc416c2bb8b53
  have hBridge3 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31658547041 : Int) * (31658547041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1002263600747209855681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P01AtanDown ^ 2) = (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanDown) := pow_two q11EdgeS001G026082P01AtanDown
  have hBridge10 : (q11EdgeS001G026082P01AtanDown ^ 2) = N3.frac (1002263600747209855681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1011369358735182369537201062928075736921741047441929178578128961438399225803608057305401425608605661822401 : Int) * (1002263600747209855681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1013658695171320480929586606293227346151004371145250580717096089909097804350529804188294040023871078569280081065555742662910081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P01AtanP5 * (q11EdgeS001G026082P01AtanDown ^ 2)) = N3.frac (1013658695171320480929586606293227346151004371145250580717096089909097804350529804188294040023871078569280081065555742662910081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1013658695171320480929586606293227346151004371145250580717096089909097804350529804188294040023871078569280081065555742662910081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1013658695171320480929586606293227346151004371145250580717096089909097804350529804188294040023871078569280081065555742662910081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P01AtanP5 * (q11EdgeS001G026082P01AtanDown ^ 2)) = q11EdgeS001G026082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P01AtanDown ^ 2) 5 q11EdgeS001G026082P01AtanP5 q11EdgeS001G026082P01AtanP6 q11EdgeS001G026082P01AtanP5_exact hBridge19
def q11EdgeS001G026082P01AtanSeries : QI := ⟨((98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229 : Rat) / (4095 * 2 ^ 507)), ((98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G026082P01AtanShifted : QI := ⟨((98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229 : Rat) / (4095 * 2 ^ 507)), ((98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G026082P01AtanPositive : QI := ⟨((49523252328270657380840783938432459911604606525741590961254351491183535994499665095979851823776158607756230328260147233910288646795385768304852767254535438701734884881361 : Rat) / (78105926513671875 * 2 ^ 507)), ((49523252328300421812378823146342517831096660142367186964975823624727834975936432966113027543879924525696759328281905194357330850614412026064937060604919937834161402465327 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS001G026082P01AtanValue : QI := ⟨((415965396033 : Rat) / 274877906944), ((831930792067 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_83c00539d7da249b : q11EdgeS001G026082P01AtanSeries.lo = N3.frac (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7930c55be844980c : q11EdgeS001G026082P01AtanSeries.hi = N3.frac (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanSeries_exact : atser q11EdgeS001G026082P01AtanRatio = q11EdgeS001G026082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082P01AtanRatio q11EdgeS001G026082P01AtanDown q11EdgeS001G026082P01AtanUp q11EdgeS001G026082P01AtanH0 q11EdgeS001G026082P01AtanP6 q11EdgeS001G026082P01AtanSeries
    q11EdgeS001G026082P01AtanDown_exact q11EdgeS001G026082P01AtanUp_exact q11EdgeS001G026082P01AtanH0_exact q11EdgeS001G026082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P01AtanDown = N3.frac (31658547041) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G026082P01AtanUp = N3.frac (63317094083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082P01AtanH0 = N3.frac (793468116367256472800704887415528314903499820187258468220968707191776074155554721569209278191951944037675093878350492847) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9ba6d90abb2e3fa8
  have hBridge7 : q11EdgeS001G026082P01AtanP6 = N3.frac (1013658695171320480929586606293227346151004371145250580717096089909097804350529804188294040023871078569280081065555742662910081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_57b3245e72793fcd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (31658547041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31658547041 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (31658547041 : Int) * (793468116367256472800704887415528314903499820187258468220968707191776074155554721569209278191951944037675093878350492847 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (25120047687546451076272852696203112071239910432933363644999141399219797851991933504248469270813566047928136435821850209282283515727 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanH0) = N3.frac (25120047687546451076272852696203112071239910432933363644999141399219797851991933504248469270813566047928136435821850209282283515727) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31658547041 : Int) * (1013658695171320480929586606293227346151004371145250580717096089909097804350529804188294040023871078569280081065555742662910081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (32090961484599928999596060984017684577829162173298538553364754075304338252901062259167625687635659303804960423918189883901429405291620321 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanP6) = N3.frac (32090961484599928999596060984017684577829162173298538553364754075304338252901062259167625687635659303804960423918189883901429405291620321) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (32090961484599928999596060984017684577829162173298538553364754075304338252901062259167625687635659303804960423918189883901429405291620321 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (32090961484599928999596060984017684577829162173298538553364754075304338252901062259167625687635659303804960423918189883901429405291620321 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanP6) / (13 : Rat)) = N3.frac (32090961484599928999596060984017684577829162173298538553364754075304338252901062259167625687635659303804960423918189883901429405291620321) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((25120047687546451076272852696203112071239910432933363644999141399219797851991933504248469270813566047928136435821850209282283515727 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (32090961484599928999596060984017684577829162173298538553364754075304338252901062259167625687635659303804960423918189883901429405291620321 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanH0) - ((q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanP6) / (13 : Rat))) = N3.frac (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((25120047687546451076272852696203112071239910432933363644999141399219797851991933504248469270813566047928136435821850209282283515727 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (32090961484599928999596060984017684577829162173298538553364754075304338252901062259167625687635659303804960423918189883901429405291620321 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98696891278133416960437780216140518119964230564888647040846299190850052738825740341766894930156244640096214477556918216909337352115258525402003223235498459 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanH0) + ((q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanP6) / (13 : Rat))) = N3.frac (98696891278133416960437780216140518119964230564888647040846299190850052738825740341766894930156244640096214477556918216909337352115258525402003223235498459) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63317094083 : Int) * 549755813888 - (31658547041 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G026082P01AtanUp - q11EdgeS001G026082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((98696891278133416960437780216140518119964230564888647040846299190850052738825740341766894930156244640096214477556918216909337352115258525402003223235498459 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanH0) + ((q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P01AtanUp - q11EdgeS001G026082P01AtanDown)) = N3.frac (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082P01AtanSeries.lo = N3.frac (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83c00539d7da249b
  have hBridge52 : q11EdgeS001G026082P01AtanSeries.hi = N3.frac (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7930c55be844980c
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanH0) - ((q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanP6) / (13 : Rat))) = q11EdgeS001G026082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanH0) + ((q11EdgeS001G026082P01AtanDown * q11EdgeS001G026082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P01AtanUp - q11EdgeS001G026082P01AtanDown)) = q11EdgeS001G026082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dc2596944c27924a : q11EdgeS001G026082P01AtanShifted.lo = N3.frac (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d0975ce8e739976 : q11EdgeS001G026082P01AtanShifted.hi = N3.frac (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanShifted_exact : atanS q11EdgeS001G026082P01AtanReduced = q11EdgeS001G026082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082P01AtanReduced q11EdgeS001G026082P01AtanRatio q11EdgeS001G026082P01AtanIndex q11EdgeS001G026082P01AtanSeries q11EdgeS001G026082P01AtanShifted
    q11EdgeS001G026082P01AtanIndex_exact q11EdgeS001G026082P01AtanRatio_exact q11EdgeS001G026082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P01AtanSeries.lo = N3.frac (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83c00539d7da249b
  have hBridge5 : q11EdgeS001G026082P01AtanSeries.hi = N3.frac (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7930c55be844980c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082P01AtanSeries.lo) = N3.frac (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082P01AtanSeries.hi) = N3.frac (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082P01AtanShifted.lo = N3.frac (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc2596944c27924a
  have hBridge17 : q11EdgeS001G026082P01AtanShifted.hi = N3.frac (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d0975ce8e739976
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082P01AtanSeries.lo) = q11EdgeS001G026082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082P01AtanSeries.hi) = q11EdgeS001G026082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7e84aad6480ab1bf : q11EdgeS001G026082P01AtanPositive.lo = N3.frac (49523252328270657380840783938432459911604606525741590961254351491183535994499665095979851823776158607756230328260147233910288646795385768304852767254535438701734884881361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f08cf8b2b2e9622b : q11EdgeS001G026082P01AtanPositive.hi = N3.frac (49523252328300421812378823146342517831096660142367186964975823624727834975936432966113027543879924525696759328281905194357330850614412026064937060604919937834161402465327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P01AtanPositive_exact : atanP q11EdgeS001G026082P01AtanMagnitude = q11EdgeS001G026082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082P01AtanMagnitude q11EdgeS001G026082P01AtanReduced q11EdgeS001G026082P01AtanShifted q11EdgeS001G026082P01AtanPositive
    q11EdgeS001G026082P01AtanReduced_exact q11EdgeS001G026082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P01AtanMagnitude = N3.frac (5075078303107972018303) (292256309325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (292256309325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292256309324999999999 rfl
  have hInt7 : (1 : Int) * 292256309325000000000 < (5075078303107972018303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4782821993782972018302 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082P01AtanShifted.lo = N3.frac (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc2596944c27924a
  have hBridge24 : q11EdgeS001G026082P01AtanShifted.hi = N3.frac (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d0975ce8e739976
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (98696891279693910162774692836685884410980223731641638910257072733668442356704878192165691343045972849574363845464570961409112757481086096252428702767878619 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49523252328270657380840783938432459911604606525741590961254351491183535994499665095979851823776158607756230328260147233910288646795385768304852767254535438701734884881361 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P01AtanShifted.hi) = N3.frac (49523252328270657380840783938432459911604606525741590961254351491183535994499665095979851823776158607756230328260147233910288646795385768304852767254535438701734884881361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (98696891278133396743132044918185248374445810633747363008474130012770764119030672900033795602487021364492031267091556819784270283655631667501477889514696229 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49523252328300421812378823146342517831096660142367186964975823624727834975936432966113027543879924525696759328281905194357330850614412026064937060604919937834161402465327 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P01AtanShifted.lo) = N3.frac (49523252328300421812378823146342517831096660142367186964975823624727834975936432966113027543879924525696759328281905194357330850614412026064937060604919937834161402465327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082P01AtanPositive.lo = N3.frac (49523252328270657380840783938432459911604606525741590961254351491183535994499665095979851823776158607756230328260147233910288646795385768304852767254535438701734884881361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e84aad6480ab1bf
  have hBridge46 : q11EdgeS001G026082P01AtanPositive.hi = N3.frac (49523252328300421812378823146342517831096660142367186964975823624727834975936432966113027543879924525696759328281905194357330850614412026064937060604919937834161402465327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f08cf8b2b2e9622b
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (49523252328270657380840783938432459911604606525741590961254351491183535994499665095979851823776158607756230328260147233910288646795385768304852767254535438701734884881361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49523252328270657380840783938432459911604606525741590961254351491183535994499665095979851823776158607756230328260147233910288646795385768304852767254535438701734884881361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P01AtanShifted.hi) = q11EdgeS001G026082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (49523252328300421812378823146342517831096660142367186964975823624727834975936432966113027543879924525696759328281905194357330850614412026064937060604919937834161402465327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49523252328300421812378823146342517831096660142367186964975823624727834975936432966113027543879924525696759328281905194357330850614412026064937060604919937834161402465327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P01AtanShifted.lo) = q11EdgeS001G026082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082P01AtanValue_exact : atanI q11EdgeS001G026082P01AtanArgument = q11EdgeS001G026082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082P01AtanArgument q11EdgeS001G026082P01AtanMagnitude q11EdgeS001G026082P01AtanPositive q11EdgeS001G026082P01AtanValue
    q11EdgeS001G026082P01AtanMagnitude_exact q11EdgeS001G026082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P01AtanArgument = N3.frac (5075078303107972018303) (292256309325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (292256309325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292256309324999999999 rfl
  have hInt7 : (0 : Int) * 292256309325000000000 ≤ (5075078303107972018303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5075078303107972018303 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P01AtanPositive.lo = N3.frac (49523252328270657380840783938432459911604606525741590961254351491183535994499665095979851823776158607756230328260147233910288646795385768304852767254535438701734884881361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e84aad6480ab1bf
  have hBridge10 : q11EdgeS001G026082P01AtanPositive.hi = N3.frac (49523252328300421812378823146342517831096660142367186964975823624727834975936432966113027543879924525696759328281905194357330850614412026064937060604919937834161402465327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f08cf8b2b2e9622b
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1663861584132 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (49523252328270657380840783938432459911604606525741590961254351491183535994499665095979851823776158607756230328260147233910288646795385768304852767254535438701734884881361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19369390033049510671266223910872584625323692431087226069165918272490860964660019884802338199453478632960324419713528302257130823266738535912523455120391431109205752283136 rfl
  have hInt13 : (49523252328270657380840783938432459911604606525741590961254351491183535994499665095979851823776158607756230328260147233910288646795385768304852767254535438701734884881361 : Int) * 1099511627776 < ((1663861584132 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13356524369623099088753336168495136391100011618098199499520795966653836047735347064042854740181720399102373264618401606880429395374376416610377717922808568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS001G026082P01AtanPositive.lo) = N3.frac (1663861584132) 1099511627776 := root129_rdn_cert (1663861584132 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1663861584134 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (49523252328300421812378823146342517831096660142367186964975823624727834975936432966113027543879924525696759328281905194357330850614412026064937060604919937834161402465327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19369814200593701663744141894652694721976906779858179776795029317705612058649262847489777322280161977354261243594796558747494993701656644041575638649931564562749170122751 rfl
  have hInt17 : (49523252328300421812378823146342517831096660142367186964975823624727834975936432966113027543879924525696759328281905194357330850614412026064937060604919937834161402465327 : Int) * 1099511627776 ≤ (1663861584134 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13356100202078908096275418184715026294446797269327245791891684921439084953746104101355415617355037054708436440737133350390065224939458308481325534393268435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS001G026082P01AtanPositive.hi) = N3.frac (1663861584134) 1099511627776 := root129_rup_cert (1663861584134 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082P01AtanValue.lo = N3.frac (415965396033) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G026082P01AtanValue.hi = N3.frac (831930792067) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663861584132 : Int) * 274877906944 = (415965396033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082P01AtanPositive.lo) = q11EdgeS001G026082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663861584134 : Int) * 549755813888 = (831930792067 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082P01AtanPositive.hi) = q11EdgeS001G026082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082P01 : EV := ⟨⟨((-114513313979 : Rat) / 274877906944), ((-458053255913 : Rat) / 1099511627776)⟩, ⟨((1554938052755 : Rat) / 2199023255552), ((1554938052757 : Rat) / 2199023255552)⟩, ⟨((415965396033 : Rat) / 274877906944), ((831930792067 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G026082P01AtU_exact : edge q11EdgeS001G026082P01U q11EdgeS001G026082Y = q11EdgeS001G026082P01 := by
  refine q11Edge082_exact q11EdgeS001G026082P01U q11EdgeS001G026082Y q11EdgeS001G026082P01LogArgument q11EdgeS001G026082P01AtanArgument q11EdgeS001G026082P01LogValue q11EdgeS001G026082P01AtanValue q11EdgeS001G026082P01
    q11EdgeS001G026082P01LogArgument_exact q11EdgeS001G026082P01AtanArgument_exact q11EdgeS001G026082P01LogValue_exact q11EdgeS001G026082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P01U = N3.frac (5075078303107972018303) (2506515035971111922500) := rfl
  have hBridge5 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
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
  have hInt17 : 0 < (2506515035971111922500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2506515035971111922499 rfl
  have hInt18 : (0 : Int) * 2506515035971111922500 ≤ (5075078303107972018303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5075078303107972018303 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082P01LogValue.lo = N3.frac (1554938052755) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G026082P01LogValue.hi = N3.frac (1554938052757) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1554938052755 : Int) * (2199023255552 : Int) = (1554938052755 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.lo) = N3.frac (1554938052755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1554938052757 : Int) * (2199023255552 : Int) = (1554938052757 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.hi) = N3.frac (1554938052757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082P01AtanValue.lo = N3.frac (415965396033) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G026082P01AtanValue.hi = N3.frac (831930792067) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1554938052755 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-644085202797 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.lo) - (1 : Rat)) = N3.frac (-644085202797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5511884854491232925641311518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5075078303107972018303 : Int) * (-644085202797 : Int) * (5511884854491232925641311518720000 : Int) = (-3268782838067952792796089150793491 : Int) * 2506515035971111922500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3268782838067952792796089150793491) (5511884854491232925641311518720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2153080021285637861578637312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (415965396033 : Int) * (2153080021285637861578637312 : Int) = (379901598285989299711640625 : Int) * 1002606014388444769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082P01AtanValue.lo) = N3.frac (379901598285989299711640625) (2153080021285637861578637312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5511884854491232925641311518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2153080021285637861578637312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5511884854491232925641311518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3268782838067952792796089150793491 : Int) * 2153080021285637861578637312 + (379901598285989299711640625 : Int) * 5511884854491232925641311518720000) * (5511884854491232925641311518720000 : Int) = (-2296234746455820185534289150793491 : Int) * 5511884854491232925641311518720000 * 2153080021285637861578637312 := rfl
  have hBridge57 : ((q11EdgeS001G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P01AtanValue.lo)) = N3.frac (-2296234746455820185534289150793491) (5511884854491232925641311518720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1554938052757 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-644085202795 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.hi) - (1 : Rat)) = N3.frac (-644085202795) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1102376970898246585128262303744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5075078303107972018303 : Int) * (-644085202795 : Int) * (1102376970898246585128262303744000 : Int) = (-653756567611560527237974641351377 : Int) * 2506515035971111922500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.hi) - (1 : Rat))) = N3.frac (-653756567611560527237974641351377) (1102376970898246585128262303744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (831930792067 : Int) * (4306160042571275723157274624 : Int) = (759803196572891900389921875 : Int) * 1002606014388444769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082P01AtanValue.hi) = N3.frac (759803196572891900389921875) (4306160042571275723157274624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1102376970898246585128262303744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1102376970898246585128262303744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-653756567611560527237974641351377 : Int) * 4306160042571275723157274624 + (759803196572891900389921875 : Int) * 1102376970898246585128262303744000) * (1102376970898246585128262303744000 : Int) = (-459246949288900200738154641351377 : Int) * 1102376970898246585128262303744000 * 4306160042571275723157274624 := rfl
  have hBridge77 : ((q11EdgeS001G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P01AtanValue.hi)) = N3.frac (-459246949288900200738154641351377) (1102376970898246585128262303744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5511884854491232925641311518720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-458053255916 : Int) * 5511884854491232925641311518720000 ≤ (-2296234746455820185534289150793491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2347638201180471054122773311913984 rfl
  have hInt80 : (-2296234746455820185534289150793491 : Int) * 1099511627776 < ((-458053255916 : Int)+1) * 5511884854491232925641311518720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3164246653310761871518538206806015 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P01AtanValue.lo))) = N3.frac (-458053255916) 1099511627776 := root129_rdn_cert (-458053255916 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1102376970898246585128262303744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-458053255913 : Int)-1) * 1102376970898246585128262303744000 < (-459246949288900200738154641351377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753888109210953068307626692968447 rfl
  have hInt84 : (-459246949288900200738154641351377 : Int) * 1099511627776 ≤ (-458053255913 : Int) * 1102376970898246585128262303744000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348488861687293516820635610775552 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P01AtanValue.hi))) = N3.frac (-458053255913) 1099511627776 := root129_rup_cert (-458053255913 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082P01.g.lo = N3.frac (-114513313979) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-458053255916 : Int) * 274877906944 = (-114513313979 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P01AtanValue.lo))) = q11EdgeS001G026082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082P01.g.hi = N3.frac (-458053255913) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-458053255913 : Int) * 1099511627776 = (-458053255913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P01AtanValue.hi))) = q11EdgeS001G026082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082P01.l.lo = N3.frac (1554938052755) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1554938052755 : Int) * 2199023255552 = (1554938052755 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.lo) = q11EdgeS001G026082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082P01.l.hi = N3.frac (1554938052757) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1554938052757 : Int) * 2199023255552 = (1554938052757 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P01LogValue.hi) = q11EdgeS001G026082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082P01.a.lo = N3.frac (415965396033) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (415965396033 : Int) * 274877906944 = (415965396033 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G026082P01AtanValue.lo = q11EdgeS001G026082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082P01.a.hi = N3.frac (831930792067) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (831930792067 : Int) * 549755813888 = (831930792067 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G026082P01AtanValue.hi = q11EdgeS001G026082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082P01_exact : edge (q11EdgeS001G026082X - pinnedEdge 1) q11EdgeS001G026082Y = q11EdgeS001G026082P01 := by
  rw [q11EdgeS001G026082P01U_exact]
  exact q11EdgeS001G026082P01AtU_exact

end Li2Lean.P0.Q11Data
end
