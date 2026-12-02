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
def q11EdgeS001G026082P03U : Rat := ((2224224772057597018839 : Rat) / 1253257517985555961250)
def q11EdgeS001G026082P03LogArgument : Rat := ((4968529274219736936682332625995140120907921 : Rat) / 1570654406387316123692766985255411501562500)
def q11EdgeS001G026082P03AtanArgument : Rat := ((741408257352532339613 : Rat) / 48709384887500000000)
theorem q11EdgeS001G026082P03U_exact : q11EdgeS001G026082X - pinnedEdge 3 = q11EdgeS001G026082P03U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253257517985555961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 32 - (20 : Int) * 5013030071942223845000) * (1253257517985555961250 : Int) = (2224224772057597018839 : Int) * 5013030071942223845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G026082X - pinnedEdge 3) = N3.frac (2224224772057597018839) (1253257517985555961250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082P03U = N3.frac (2224224772057597018839) (1253257517985555961250) := rfl
  have hInt9 : (1253257517985555961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253257517985555961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2224224772057597018839 : Int) * 1253257517985555961250 = (2224224772057597018839 : Int) * 1253257517985555961250 := rfl
  have hBridge12 : (q11EdgeS001G026082X - pinnedEdge 3) = q11EdgeS001G026082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082P03LogArgument_exact : q11EdgeS001G026082P03U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082P03LogArgument := by
  have hBridge1 : q11EdgeS001G026082P03U = N3.frac (2224224772057597018839) (1253257517985555961250) := rfl
  have hInt2 : (1253257517985555961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253257517985555961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570654406387316123692766985255411501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224224772057597018839 : Int) * (2224224772057597018839 : Int) * (1570654406387316123692766985255411501562500 : Int) = (4947175836634669416193426375995140120907921 : Int) * 1253257517985555961250 * 1253257517985555961250 := rfl
  have hBridge6 : (q11EdgeS001G026082P03U * q11EdgeS001G026082P03U) = N3.frac (4947175836634669416193426375995140120907921) (1570654406387316123692766985255411501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03U ^ 2) = (q11EdgeS001G026082P03U * q11EdgeS001G026082P03U) := pow_two q11EdgeS001G026082P03U
  have hBridge8 : (q11EdgeS001G026082P03U ^ 2) = N3.frac (4947175836634669416193426375995140120907921) (1570654406387316123692766985255411501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt10 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116902523730000000 : Int) * (116902523730000000 : Int) * (1005218820087882319163370870563463361 : Int) = (13666200054443213112900000000000000 : Int) * 1002606014388444769 * 1002606014388444769 := rfl
  have hBridge14 : (q11EdgeS001G026082Y * q11EdgeS001G026082Y) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G026082Y ^ 2) = (q11EdgeS001G026082Y * q11EdgeS001G026082Y) := pow_two q11EdgeS001G026082Y
  have hBridge16 : (q11EdgeS001G026082Y ^ 2) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := hBridge15.trans hBridge14
  have hInt17 : (1570654406387316123692766985255411501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570654406387316123692766985255411501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4947175836634669416193426375995140120907921 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 1570654406387316123692766985255411501562500) * (1570654406387316123692766985255411501562500 : Int) = (4968529274219736936682332625995140120907921 : Int) * 1570654406387316123692766985255411501562500 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082P03U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (4968529274219736936682332625995140120907921) (1570654406387316123692766985255411501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082P03LogArgument = N3.frac (4968529274219736936682332625995140120907921) (1570654406387316123692766985255411501562500) := rfl
  have hInt23 : (1570654406387316123692766985255411501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570654406387316123692766985255411501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4968529274219736936682332625995140120907921 : Int) * 1570654406387316123692766985255411501562500 = (4968529274219736936682332625995140120907921 : Int) * 1570654406387316123692766985255411501562500 := rfl
  have hBridge26 : ((q11EdgeS001G026082P03U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082P03AtanArgument_exact : q11EdgeS001G026082P03U / q11EdgeS001G026082Y = q11EdgeS001G026082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G026082P03U = N3.frac (2224224772057597018839) (1253257517985555961250) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (1253257517985555961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48709384887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2224224772057597018839 : Int) * 1002606014388444769 * (48709384887500000000 : Int) = (741408257352532339613 : Int) * 1253257517985555961250 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082P03U / q11EdgeS001G026082Y) = N3.frac (741408257352532339613) (48709384887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082P03AtanArgument = N3.frac (741408257352532339613) (48709384887500000000) := rfl
  have hInt10 : (48709384887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48709384887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (741408257352532339613 : Int) * 48709384887500000000 = (741408257352532339613 : Int) * 48709384887500000000 := rfl
  have hBridge13 : (q11EdgeS001G026082P03U / q11EdgeS001G026082Y) = q11EdgeS001G026082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082P03LogK : Int := 2
def q11EdgeS001G026082P03LogDown : Rat := ((434767483519 : Rat) / 549755813888)
def q11EdgeS001G026082P03LogUp : Rat := ((869534967039 : Rat) / 1099511627776)
def q11EdgeS001G026082P03LogY : Rat := ((-114988330369 : Rat) / 984523297407)
theorem q11EdgeS001G026082P03LogK_exact : logRed q11EdgeS001G026082P03LogArgument = q11EdgeS001G026082P03LogK := by
  have hBridge1 : q11EdgeS001G026082P03LogArgument = N3.frac (4968529274219736936682332625995140120907921) (1570654406387316123692766985255411501562500) := rfl
  have hInt2 : (1570654406387316123692766985255411501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-669292110540256402078791580119384877509519 : Int) * 4968529274219736936682332625995140120907921 + (2117205052047298324319256358093937168844544 : Int) * 1570654406387316123692766985255411501562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082P03LogArgument.num = (4968529274219736936682332625995140120907921 : Int) ∧ q11EdgeS001G026082P03LogArgument.den = (1570654406387316123692766985255411501562500 : Nat) := N3.canonical hInt2 (-669292110540256402078791580119384877509519) (2117205052047298324319256358093937168844544) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4968529274219736936682332625995140120907921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4968529274219736936682332625995140120907921 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4968529274219736936682332625995140120907921 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570654406387316123692766985255411501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570654406387316123692766985255411501562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570654406387316123692766985255411501562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570654406387316123692766985255411501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3141308812774632247385533970510823003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4968529274219736936682332625995140120907921 : Int) * 1 * (3141308812774632247385533970510823003125000 : Int) = (4968529274219736936682332625995140120907921 : Int) * 1570654406387316123692766985255411501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082P03LogArgument / pow2z (1 : Int)) = N3.frac (4968529274219736936682332625995140120907921) (3141308812774632247385533970510823003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3141308812774632247385533970510823003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3141308812774632247385533970510823003124999 rfl
  have hInt41 : (4 : Int) * 3141308812774632247385533970510823003125000 < (4968529274219736936682332625995140120907921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2340352571560681820504861995942128350223762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G026082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G026082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4968529274219736936682332625995140120907921 : Int) - (Nat.log2 1570654406387316123692766985255411501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G026082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G026082P03LogDown_exact : rdn (q11EdgeS001G026082P03LogArgument / pow2z q11EdgeS001G026082P03LogK) = q11EdgeS001G026082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G026082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P03LogArgument = N3.frac (4968529274219736936682332625995140120907921) (1570654406387316123692766985255411501562500) := rfl
  have hInt10 : (1570654406387316123692766985255411501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4968529274219736936682332625995140120907921 : Int) * 1 * (6282617625549264494771067941021646006250000 : Int) = (4968529274219736936682332625995140120907921 : Int) * 1570654406387316123692766985255411501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P03LogArgument / pow2z q11EdgeS001G026082P03LogK) = N3.frac (4968529274219736936682332625995140120907921) (6282617625549264494771067941021646006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6282617625549264494771067941021646006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869534967038 : Int) * 6282617625549264494771067941021646006250000 ≤ (4968529274219736936682332625995140120907921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5713302452199105176273638115575577734513696 rfl
  have hInt18 : (4968529274219736936682332625995140120907921 : Int) * 1099511627776 < ((869534967038 : Int)+1) * 6282617625549264494771067941021646006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569315173350159318497429825446068271736303 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082P03LogArgument / pow2z q11EdgeS001G026082P03LogK)) = N3.frac (869534967038) 1099511627776 := root129_rdn_cert (869534967038 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P03LogDown = N3.frac (434767483519) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869534967038 : Int) * 549755813888 = (434767483519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082P03LogArgument / pow2z q11EdgeS001G026082P03LogK)) = q11EdgeS001G026082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P03LogUp_exact : rup (q11EdgeS001G026082P03LogArgument / pow2z q11EdgeS001G026082P03LogK) = q11EdgeS001G026082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G026082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P03LogArgument = N3.frac (4968529274219736936682332625995140120907921) (1570654406387316123692766985255411501562500) := rfl
  have hInt10 : (1570654406387316123692766985255411501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4968529274219736936682332625995140120907921 : Int) * 1 * (6282617625549264494771067941021646006250000 : Int) = (4968529274219736936682332625995140120907921 : Int) * 1570654406387316123692766985255411501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P03LogArgument / pow2z q11EdgeS001G026082P03LogK) = N3.frac (4968529274219736936682332625995140120907921) (6282617625549264494771067941021646006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6282617625549264494771067941021646006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869534967039 : Int)-1) * 6282617625549264494771067941021646006250000 < (4968529274219736936682332625995140120907921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5713302452199105176273638115575577734513695 rfl
  have hInt18 : (4968529274219736936682332625995140120907921 : Int) * 1099511627776 ≤ (869534967039 : Int) * 6282617625549264494771067941021646006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 569315173350159318497429825446068271736304 rfl
  have hBridge19 : (rup (q11EdgeS001G026082P03LogArgument / pow2z q11EdgeS001G026082P03LogK)) = N3.frac (869534967039) 1099511627776 := root129_rup_cert (869534967039 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P03LogUp = N3.frac (869534967039) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869534967039 : Int) * 1099511627776 = (869534967039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082P03LogArgument / pow2z q11EdgeS001G026082P03LogK)) = q11EdgeS001G026082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P03LogY_exact : logCoordinate q11EdgeS001G026082P03LogDown = q11EdgeS001G026082P03LogY := by
  have hBridge1 : q11EdgeS001G026082P03LogDown = N3.frac (434767483519) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((434767483519 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114988330369 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082P03LogDown - (1 : Rat)) = N3.frac (-114988330369) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((434767483519 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (984523297407 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082P03LogDown + (1 : Rat)) = N3.frac (984523297407) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114988330369 : Int) * 549755813888 * (984523297407 : Int) = (-114988330369 : Int) * 549755813888 * (984523297407 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082P03LogDown - (1 : Rat)) / (q11EdgeS001G026082P03LogDown + (1 : Rat))) = N3.frac (-114988330369) (984523297407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082P03LogDown = ((q11EdgeS001G026082P03LogDown - (1 : Rat)) / (q11EdgeS001G026082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082P03LogDown = N3.frac (-114988330369) (984523297407) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt23 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114988330369 : Int) * 984523297407 = (-114988330369 : Int) * 984523297407 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082P03LogDown = q11EdgeS001G026082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082P03LogH0 : Rat := ((10027514920114230793348854991153128581998954053410708717105490954043248535869652230581169114030160830089152941844342797196 : Rat) / 9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905)
def q11EdgeS001G026082P03LogH1 : Rat := ((3461053973217724948765491351627187696415837271118845221397413900032257989945760094555769565900331 : Rat) / 10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345)
def q11EdgeS001G026082P03LogH2 : Rat := ((2145798394532056438032916487698243447187924000032302352581564410028636256 : Rat) / 10624359928118341265381072396862384194012283428175114162123045655675831905)
def q11EdgeS001G026082P03LogH3 : Rat := ((316531668382557751230313256726784265386767717975 : Rat) / 2192203039847917891496775142961109208396894775469)
def q11EdgeS001G026082P03LogH4 : Rat := ((36300162288209180105204 : Rat) / 323095374379050724307883)
def q11EdgeS001G026082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P03LogP1 : Rat := ((13222316121050287676161 : Rat) / 969286123137152172923649)
def q11EdgeS001G026082P03LogP2 : Rat := ((174829643604986325743384964233335673607697921 : Rat) / 939515588506250524927189346983332517884383475201)
def q11EdgeS001G026082P03LogP3 : Rat := ((2311652815075687027362266918645259283416781002531677148607960961281 : Rat) / 910659422410143537032663348302490073772481436700724071039118199057928449)
def q11EdgeS001G026082P03LogP4 : Rat := ((30565404283046536065203860153444789728182287543383478575854724828877824123768429187722241 : Rat) / 882689541046246263460843507025818115854074011491697463133346987346486164199346953042597781990401)
def q11EdgeS001G026082P03LogP5 : Rat := ((404145437798145723960468793846462355806243431965980425749739902067750484127082374680237102794494997332625196801 : Rat) / 855578723174428192984668704613141741359393091441068643344796207054728966839806312750006332621811916658531379038623893249)
def q11EdgeS001G026082P03LogP6 : Rat := ((5343738737447348484727661220646315759067227651438411234729867877886346286304238786056994953609675982637048571472057543617717581160961 : Rat) / 829300583624376236910619320741124274891929953154424659642346511713467245135646895479667873718039420431213553327195736717527472194842407203545601)
theorem q11EdgeS001G026082P03LogH6_exact : hsum (q11EdgeS001G026082P03LogY ^ 2) 6 0 = q11EdgeS001G026082P03LogH6 := by
  have hBridge1 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt2 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge6 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge8 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082P03LogH5_exact : hsum (q11EdgeS001G026082P03LogY ^ 2) 5 1 = q11EdgeS001G026082P03LogH5 := by
  have hBridge1 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt2 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge6 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge8 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13222316121050287676161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 969286123137152172923649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH6)) = q11EdgeS001G026082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P03LogY ^ 2) 5 0 q11EdgeS001G026082P03LogH6 q11EdgeS001G026082P03LogH5 q11EdgeS001G026082P03LogH6_exact hBridge32
theorem q11EdgeS001G026082P03LogH4_exact : hsum (q11EdgeS001G026082P03LogY ^ 2) 4 2 = q11EdgeS001G026082P03LogH4 := by
  have hBridge1 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt2 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge6 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge8 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P03LogH4 = N3.frac (36300162288209180105204) (323095374379050724307883) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13222316121050287676161 : Int) * (1 : Int) * (969286123137152172923649 : Int) = (1202028738277298879651 : Int) * 969286123137152172923649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH5) = N3.frac (1202028738277298879651) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (323095374379050724307883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 969286123137152172923649 + (1202028738277298879651 : Int) * 9) * (323095374379050724307883 : Int) = (36300162288209180105204 : Int) * 9 * 969286123137152172923649 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH5)) = N3.frac (36300162288209180105204) (323095374379050724307883) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323095374379050724307883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (323095374379050724307883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36300162288209180105204 : Int) * 323095374379050724307883 = (36300162288209180105204 : Int) * 323095374379050724307883 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH5)) = q11EdgeS001G026082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P03LogY ^ 2) 4 1 q11EdgeS001G026082P03LogH5 q11EdgeS001G026082P03LogH4 q11EdgeS001G026082P03LogH5_exact hBridge32
theorem q11EdgeS001G026082P03LogH3_exact : hsum (q11EdgeS001G026082P03LogY ^ 2) 3 3 = q11EdgeS001G026082P03LogH3 := by
  have hBridge1 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt2 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge6 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge8 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P03LogH3 = N3.frac (316531668382557751230313256726784265386767717975) (2192203039847917891496775142961109208396894775469) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P03LogH4 = N3.frac (36300162288209180105204) (323095374379050724307883) := rfl
  have hInt19 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (323095374379050724307883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (313171862835416841642396448994444172628127825067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13222316121050287676161 : Int) * (36300162288209180105204 : Int) * (313171862835416841642396448994444172628127825067 : Int) = (479972221020129941130972533191441822662841844 : Int) * 969286123137152172923649 * 323095374379050724307883 := rfl
  have hBridge23 : ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH4) = N3.frac (479972221020129941130972533191441822662841844) (313171862835416841642396448994444172628127825067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (313171862835416841642396448994444172628127825067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2192203039847917891496775142961109208396894775469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 313171862835416841642396448994444172628127825067 + (479972221020129941130972533191441822662841844 : Int) * 7) * (2192203039847917891496775142961109208396894775469 : Int) = (316531668382557751230313256726784265386767717975 : Int) * 7 * 313171862835416841642396448994444172628127825067 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH4)) = N3.frac (316531668382557751230313256726784265386767717975) (2192203039847917891496775142961109208396894775469) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2192203039847917891496775142961109208396894775469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2192203039847917891496775142961109208396894775469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (316531668382557751230313256726784265386767717975 : Int) * 2192203039847917891496775142961109208396894775469 = (316531668382557751230313256726784265386767717975 : Int) * 2192203039847917891496775142961109208396894775469 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH4)) = q11EdgeS001G026082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P03LogY ^ 2) 3 2 q11EdgeS001G026082P03LogH4 q11EdgeS001G026082P03LogH3 q11EdgeS001G026082P03LogH4_exact hBridge32
theorem q11EdgeS001G026082P03LogH2_exact : hsum (q11EdgeS001G026082P03LogY ^ 2) 2 4 = q11EdgeS001G026082P03LogH2 := by
  have hBridge1 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt2 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge6 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge8 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P03LogH2 = N3.frac (2145798394532056438032916487698243447187924000032302352581564410028636256) (10624359928118341265381072396862384194012283428175114162123045655675831905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P03LogH3 = N3.frac (316531668382557751230313256726784265386767717975) (2192203039847917891496775142961109208396894775469) := rfl
  have hInt19 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2192203039847917891496775142961109208396894775469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2124871985623668253076214479372476838802456685635022832424609131135166381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13222316121050287676161 : Int) * (316531668382557751230313256726784265386767717975 : Int) * (2124871985623668253076214479372476838802456685635022832424609131135166381 : Int) = (4185281781677636991340401665153321677093462879455904031391055778693975 : Int) * 969286123137152172923649 * 2192203039847917891496775142961109208396894775469 := rfl
  have hBridge23 : ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH3) = N3.frac (4185281781677636991340401665153321677093462879455904031391055778693975) (2124871985623668253076214479372476838802456685635022832424609131135166381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2124871985623668253076214479372476838802456685635022832424609131135166381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10624359928118341265381072396862384194012283428175114162123045655675831905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2124871985623668253076214479372476838802456685635022832424609131135166381 + (4185281781677636991340401665153321677093462879455904031391055778693975 : Int) * 5) * (10624359928118341265381072396862384194012283428175114162123045655675831905 : Int) = (2145798394532056438032916487698243447187924000032302352581564410028636256 : Int) * 5 * 2124871985623668253076214479372476838802456685635022832424609131135166381 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH3)) = N3.frac (2145798394532056438032916487698243447187924000032302352581564410028636256) (10624359928118341265381072396862384194012283428175114162123045655675831905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10624359928118341265381072396862384194012283428175114162123045655675831905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10624359928118341265381072396862384194012283428175114162123045655675831905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2145798394532056438032916487698243447187924000032302352581564410028636256 : Int) * 10624359928118341265381072396862384194012283428175114162123045655675831905 = (2145798394532056438032916487698243447187924000032302352581564410028636256 : Int) * 10624359928118341265381072396862384194012283428175114162123045655675831905 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH3)) = q11EdgeS001G026082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P03LogY ^ 2) 2 3 q11EdgeS001G026082P03LogH3 q11EdgeS001G026082P03LogH2 q11EdgeS001G026082P03LogH3_exact hBridge32
theorem q11EdgeS001G026082P03LogH1_exact : hsum (q11EdgeS001G026082P03LogY ^ 2) 1 5 = q11EdgeS001G026082P03LogH1 := by
  have hBridge1 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt2 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge6 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge8 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P03LogH1 = N3.frac (3461053973217724948765491351627187696415837271118845221397413900032257989945760094555769565900331) (10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P03LogH2 = N3.frac (2145798394532056438032916487698243447187924000032302352581564410028636256) (10624359928118341265381072396862384194012283428175114162123045655675831905) := rfl
  have hInt19 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10624359928118341265381072396862384194012283428175114162123045655675831905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13222316121050287676161 : Int) * (2145798394532056438032916487698243447187924000032302352581564410028636256 : Int) * (10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 : Int) = (28372424704545035306655490971228356983327226428910642545508949240367351392744166056778191493216 : Int) * 969286123137152172923649 * 10624359928118341265381072396862384194012283428175114162123045655675831905 := rfl
  have hBridge23 : ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH2) = N3.frac (28372424704545035306655490971228356983327226428910642545508949240367351392744166056778191493216) (10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 + (28372424704545035306655490971228356983327226428910642545508949240367351392744166056778191493216 : Int) * 3) * (10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 : Int) = (3461053973217724948765491351627187696415837271118845221397413900032257989945760094555769565900331 : Int) * 3 * 10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH2)) = N3.frac (3461053973217724948765491351627187696415837271118845221397413900032257989945760094555769565900331) (10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3461053973217724948765491351627187696415837271118845221397413900032257989945760094555769565900331 : Int) * 10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 = (3461053973217724948765491351627187696415837271118845221397413900032257989945760094555769565900331 : Int) * 10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH2)) = q11EdgeS001G026082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P03LogY ^ 2) 1 4 q11EdgeS001G026082P03LogH2 q11EdgeS001G026082P03LogH1 q11EdgeS001G026082P03LogH2_exact hBridge32
theorem q11EdgeS001G026082P03LogH0_exact : hsum (q11EdgeS001G026082P03LogY ^ 2) 0 6 = q11EdgeS001G026082P03LogH0 := by
  have hBridge1 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt2 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge6 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge8 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P03LogH0 = N3.frac (10027514920114230793348854991153128581998954053410708717105490954043248535869652230581169114030160830089152941844342797196) (9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P03LogH1 = N3.frac (3461053973217724948765491351627187696415837271118845221397413900032257989945760094555769565900331) (10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345) := rfl
  have hInt19 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13222316121050287676161 : Int) * (3461053973217724948765491351627187696415837271118845221397413900032257989945760094555769565900331 : Int) * (9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 : Int) = (45763149745901875194386770666474932806034653264907878082868538404743922738578581831095233442355135739620186393730709291 : Int) * 969286123137152172923649 * 10298044645539539740376507581967878018297530134069803736555714852375671915659047785496974123221345 := rfl
  have hBridge23 : ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH1) = N3.frac (45763149745901875194386770666474932806034653264907878082868538404743922738578581831095233442355135739620186393730709291) (9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 + (45763149745901875194386770666474932806034653264907878082868538404743922738578581831095233442355135739620186393730709291 : Int) * 1) * (9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 : Int) = (10027514920114230793348854991153128581998954053410708717105490954043248535869652230581169114030160830089152941844342797196 : Int) * 1 * 9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH1)) = N3.frac (10027514920114230793348854991153128581998954053410708717105490954043248535869652230581169114030160830089152941844342797196) (9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10027514920114230793348854991153128581998954053410708717105490954043248535869652230581169114030160830089152941844342797196 : Int) * 9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 = (10027514920114230793348854991153128581998954053410708717105490954043248535869652230581169114030160830089152941844342797196 : Int) * 9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P03LogY ^ 2) * q11EdgeS001G026082P03LogH1)) = q11EdgeS001G026082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P03LogY ^ 2) 0 5 q11EdgeS001G026082P03LogH1 q11EdgeS001G026082P03LogH0 q11EdgeS001G026082P03LogH1_exact hBridge32
theorem q11EdgeS001G026082P03LogP0_exact : (q11EdgeS001G026082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P03LogP0 := by
  have hBridge1 : q11EdgeS001G026082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082P03LogP1_exact : (q11EdgeS001G026082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P03LogP1 := by
  have hBridge1 : q11EdgeS001G026082P03LogP1 = N3.frac (13222316121050287676161) (969286123137152172923649) := rfl
  have hBridge2 : q11EdgeS001G026082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt4 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge8 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge10 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13222316121050287676161 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 1 * 969286123137152172923649 := rfl
  have hBridge15 : (q11EdgeS001G026082P03LogP0 * (q11EdgeS001G026082P03LogY ^ 2)) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13222316121050287676161 : Int) * 969286123137152172923649 = (13222316121050287676161 : Int) * 969286123137152172923649 := rfl
  have hBridge19 : (q11EdgeS001G026082P03LogP0 * (q11EdgeS001G026082P03LogY ^ 2)) = q11EdgeS001G026082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P03LogY ^ 2) 0 q11EdgeS001G026082P03LogP0 q11EdgeS001G026082P03LogP1 q11EdgeS001G026082P03LogP0_exact hBridge19
theorem q11EdgeS001G026082P03LogP2_exact : (q11EdgeS001G026082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P03LogP2 := by
  have hBridge1 : q11EdgeS001G026082P03LogP2 = N3.frac (174829643604986325743384964233335673607697921) (939515588506250524927189346983332517884383475201) := rfl
  have hBridge2 : q11EdgeS001G026082P03LogP1 = N3.frac (13222316121050287676161) (969286123137152172923649) := rfl
  have hBridge3 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt4 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge8 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge10 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge9.trans hBridge8
  have hInt11 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (939515588506250524927189346983332517884383475201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13222316121050287676161 : Int) * (13222316121050287676161 : Int) * (939515588506250524927189346983332517884383475201 : Int) = (174829643604986325743384964233335673607697921 : Int) * 969286123137152172923649 * 969286123137152172923649 := rfl
  have hBridge15 : (q11EdgeS001G026082P03LogP1 * (q11EdgeS001G026082P03LogY ^ 2)) = N3.frac (174829643604986325743384964233335673607697921) (939515588506250524927189346983332517884383475201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (939515588506250524927189346983332517884383475201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (939515588506250524927189346983332517884383475201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174829643604986325743384964233335673607697921 : Int) * 939515588506250524927189346983332517884383475201 = (174829643604986325743384964233335673607697921 : Int) * 939515588506250524927189346983332517884383475201 := rfl
  have hBridge19 : (q11EdgeS001G026082P03LogP1 * (q11EdgeS001G026082P03LogY ^ 2)) = q11EdgeS001G026082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P03LogY ^ 2) 1 q11EdgeS001G026082P03LogP1 q11EdgeS001G026082P03LogP2 q11EdgeS001G026082P03LogP1_exact hBridge19
theorem q11EdgeS001G026082P03LogP3_exact : (q11EdgeS001G026082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P03LogP3 := by
  have hBridge1 : q11EdgeS001G026082P03LogP3 = N3.frac (2311652815075687027362266918645259283416781002531677148607960961281) (910659422410143537032663348302490073772481436700724071039118199057928449) := rfl
  have hBridge2 : q11EdgeS001G026082P03LogP2 = N3.frac (174829643604986325743384964233335673607697921) (939515588506250524927189346983332517884383475201) := rfl
  have hBridge3 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt4 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge8 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge10 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge9.trans hBridge8
  have hInt11 : (939515588506250524927189346983332517884383475201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (910659422410143537032663348302490073772481436700724071039118199057928449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174829643604986325743384964233335673607697921 : Int) * (13222316121050287676161 : Int) * (910659422410143537032663348302490073772481436700724071039118199057928449 : Int) = (2311652815075687027362266918645259283416781002531677148607960961281 : Int) * 939515588506250524927189346983332517884383475201 * 969286123137152172923649 := rfl
  have hBridge15 : (q11EdgeS001G026082P03LogP2 * (q11EdgeS001G026082P03LogY ^ 2)) = N3.frac (2311652815075687027362266918645259283416781002531677148607960961281) (910659422410143537032663348302490073772481436700724071039118199057928449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (910659422410143537032663348302490073772481436700724071039118199057928449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (910659422410143537032663348302490073772481436700724071039118199057928449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2311652815075687027362266918645259283416781002531677148607960961281 : Int) * 910659422410143537032663348302490073772481436700724071039118199057928449 = (2311652815075687027362266918645259283416781002531677148607960961281 : Int) * 910659422410143537032663348302490073772481436700724071039118199057928449 := rfl
  have hBridge19 : (q11EdgeS001G026082P03LogP2 * (q11EdgeS001G026082P03LogY ^ 2)) = q11EdgeS001G026082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P03LogY ^ 2) 2 q11EdgeS001G026082P03LogP2 q11EdgeS001G026082P03LogP3 q11EdgeS001G026082P03LogP2_exact hBridge19
theorem q11EdgeS001G026082P03LogP4_exact : (q11EdgeS001G026082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P03LogP4 := by
  have hBridge1 : q11EdgeS001G026082P03LogP4 = N3.frac (30565404283046536065203860153444789728182287543383478575854724828877824123768429187722241) (882689541046246263460843507025818115854074011491697463133346987346486164199346953042597781990401) := rfl
  have hBridge2 : q11EdgeS001G026082P03LogP3 = N3.frac (2311652815075687027362266918645259283416781002531677148607960961281) (910659422410143537032663348302490073772481436700724071039118199057928449) := rfl
  have hBridge3 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt4 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge8 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge10 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge9.trans hBridge8
  have hInt11 : (910659422410143537032663348302490073772481436700724071039118199057928449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (882689541046246263460843507025818115854074011491697463133346987346486164199346953042597781990401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2311652815075687027362266918645259283416781002531677148607960961281 : Int) * (13222316121050287676161 : Int) * (882689541046246263460843507025818115854074011491697463133346987346486164199346953042597781990401 : Int) = (30565404283046536065203860153444789728182287543383478575854724828877824123768429187722241 : Int) * 910659422410143537032663348302490073772481436700724071039118199057928449 * 969286123137152172923649 := rfl
  have hBridge15 : (q11EdgeS001G026082P03LogP3 * (q11EdgeS001G026082P03LogY ^ 2)) = N3.frac (30565404283046536065203860153444789728182287543383478575854724828877824123768429187722241) (882689541046246263460843507025818115854074011491697463133346987346486164199346953042597781990401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (882689541046246263460843507025818115854074011491697463133346987346486164199346953042597781990401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (882689541046246263460843507025818115854074011491697463133346987346486164199346953042597781990401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30565404283046536065203860153444789728182287543383478575854724828877824123768429187722241 : Int) * 882689541046246263460843507025818115854074011491697463133346987346486164199346953042597781990401 = (30565404283046536065203860153444789728182287543383478575854724828877824123768429187722241 : Int) * 882689541046246263460843507025818115854074011491697463133346987346486164199346953042597781990401 := rfl
  have hBridge19 : (q11EdgeS001G026082P03LogP3 * (q11EdgeS001G026082P03LogY ^ 2)) = q11EdgeS001G026082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P03LogY ^ 2) 3 q11EdgeS001G026082P03LogP3 q11EdgeS001G026082P03LogP4 q11EdgeS001G026082P03LogP3_exact hBridge19
theorem q11EdgeS001G026082P03LogP5_exact : (q11EdgeS001G026082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P03LogP5 := by
  have hBridge1 : q11EdgeS001G026082P03LogP5 = N3.frac (404145437798145723960468793846462355806243431965980425749739902067750484127082374680237102794494997332625196801) (855578723174428192984668704613141741359393091441068643344796207054728966839806312750006332621811916658531379038623893249) := rfl
  have hBridge2 : q11EdgeS001G026082P03LogP4 = N3.frac (30565404283046536065203860153444789728182287543383478575854724828877824123768429187722241) (882689541046246263460843507025818115854074011491697463133346987346486164199346953042597781990401) := rfl
  have hBridge3 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt4 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge8 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge10 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge9.trans hBridge8
  have hInt11 : (882689541046246263460843507025818115854074011491697463133346987346486164199346953042597781990401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (855578723174428192984668704613141741359393091441068643344796207054728966839806312750006332621811916658531379038623893249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30565404283046536065203860153444789728182287543383478575854724828877824123768429187722241 : Int) * (13222316121050287676161 : Int) * (855578723174428192984668704613141741359393091441068643344796207054728966839806312750006332621811916658531379038623893249 : Int) = (404145437798145723960468793846462355806243431965980425749739902067750484127082374680237102794494997332625196801 : Int) * 882689541046246263460843507025818115854074011491697463133346987346486164199346953042597781990401 * 969286123137152172923649 := rfl
  have hBridge15 : (q11EdgeS001G026082P03LogP4 * (q11EdgeS001G026082P03LogY ^ 2)) = N3.frac (404145437798145723960468793846462355806243431965980425749739902067750484127082374680237102794494997332625196801) (855578723174428192984668704613141741359393091441068643344796207054728966839806312750006332621811916658531379038623893249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (855578723174428192984668704613141741359393091441068643344796207054728966839806312750006332621811916658531379038623893249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (855578723174428192984668704613141741359393091441068643344796207054728966839806312750006332621811916658531379038623893249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (404145437798145723960468793846462355806243431965980425749739902067750484127082374680237102794494997332625196801 : Int) * 855578723174428192984668704613141741359393091441068643344796207054728966839806312750006332621811916658531379038623893249 = (404145437798145723960468793846462355806243431965980425749739902067750484127082374680237102794494997332625196801 : Int) * 855578723174428192984668704613141741359393091441068643344796207054728966839806312750006332621811916658531379038623893249 := rfl
  have hBridge19 : (q11EdgeS001G026082P03LogP4 * (q11EdgeS001G026082P03LogY ^ 2)) = q11EdgeS001G026082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P03LogY ^ 2) 4 q11EdgeS001G026082P03LogP4 q11EdgeS001G026082P03LogP5 q11EdgeS001G026082P03LogP4_exact hBridge19
theorem q11EdgeS001G026082P03LogP6_exact : (q11EdgeS001G026082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P03LogP6 := by
  have hBridge1 : q11EdgeS001G026082P03LogP6 = N3.frac (5343738737447348484727661220646315759067227651438411234729867877886346286304238786056994953609675982637048571472057543617717581160961) (829300583624376236910619320741124274891929953154424659642346511713467245135646895479667873718039420431213553327195736717527472194842407203545601) := rfl
  have hBridge2 : q11EdgeS001G026082P03LogP5 = N3.frac (404145437798145723960468793846462355806243431965980425749739902067750484127082374680237102794494997332625196801) (855578723174428192984668704613141741359393091441068643344796207054728966839806312750006332621811916658531379038623893249) := rfl
  have hBridge3 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hInt4 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge8 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge10 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge9.trans hBridge8
  have hInt11 : (855578723174428192984668704613141741359393091441068643344796207054728966839806312750006332621811916658531379038623893249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (829300583624376236910619320741124274891929953154424659642346511713467245135646895479667873718039420431213553327195736717527472194842407203545601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (404145437798145723960468793846462355806243431965980425749739902067750484127082374680237102794494997332625196801 : Int) * (13222316121050287676161 : Int) * (829300583624376236910619320741124274891929953154424659642346511713467245135646895479667873718039420431213553327195736717527472194842407203545601 : Int) = (5343738737447348484727661220646315759067227651438411234729867877886346286304238786056994953609675982637048571472057543617717581160961 : Int) * 855578723174428192984668704613141741359393091441068643344796207054728966839806312750006332621811916658531379038623893249 * 969286123137152172923649 := rfl
  have hBridge15 : (q11EdgeS001G026082P03LogP5 * (q11EdgeS001G026082P03LogY ^ 2)) = N3.frac (5343738737447348484727661220646315759067227651438411234729867877886346286304238786056994953609675982637048571472057543617717581160961) (829300583624376236910619320741124274891929953154424659642346511713467245135646895479667873718039420431213553327195736717527472194842407203545601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (829300583624376236910619320741124274891929953154424659642346511713467245135646895479667873718039420431213553327195736717527472194842407203545601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (829300583624376236910619320741124274891929953154424659642346511713467245135646895479667873718039420431213553327195736717527472194842407203545601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5343738737447348484727661220646315759067227651438411234729867877886346286304238786056994953609675982637048571472057543617717581160961 : Int) * 829300583624376236910619320741124274891929953154424659642346511713467245135646895479667873718039420431213553327195736717527472194842407203545601 = (5343738737447348484727661220646315759067227651438411234729867877886346286304238786056994953609675982637048571472057543617717581160961 : Int) * 829300583624376236910619320741124274891929953154424659642346511713467245135646895479667873718039420431213553327195736717527472194842407203545601 := rfl
  have hBridge19 : (q11EdgeS001G026082P03LogP5 * (q11EdgeS001G026082P03LogY ^ 2)) = q11EdgeS001G026082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P03LogY ^ 2) 5 q11EdgeS001G026082P03LogP5 q11EdgeS001G026082P03LogP6 q11EdgeS001G026082P03LogP5_exact hBridge19
def q11EdgeS001G026082P03LogPositive : QI := ⟨((633116125645 : Rat) / 549755813888), ((39569757853 : Rat) / 34359738368)⟩
theorem q11EdgeS001G026082P03LogPositive_exact : logPos q11EdgeS001G026082P03LogArgument q11EdgeS001G026082P03LogK = q11EdgeS001G026082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082P03LogArgument q11EdgeS001G026082P03LogK q11EdgeS001G026082P03LogDown q11EdgeS001G026082P03LogUp q11EdgeS001G026082P03LogY q11EdgeS001G026082P03LogH0 q11EdgeS001G026082P03LogP6 q11EdgeS001G026082P03LogPositive
    q11EdgeS001G026082P03LogDown_exact q11EdgeS001G026082P03LogUp_exact q11EdgeS001G026082P03LogY_exact q11EdgeS001G026082P03LogH0_exact q11EdgeS001G026082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P03LogDown = N3.frac (434767483519) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G026082P03LogUp = N3.frac (869534967039) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082P03LogY = N3.frac (-114988330369) (984523297407) := rfl
  have hBridge7 : q11EdgeS001G026082P03LogH0 = N3.frac (10027514920114230793348854991153128581998954053410708717105490954043248535869652230581169114030160830089152941844342797196) (9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905) := rfl
  have hBridge8 : q11EdgeS001G026082P03LogP6 = N3.frac (5343738737447348484727661220646315759067227651438411234729867877886346286304238786056994953609675982637048571472057543617717581160961) (829300583624376236910619320741124274891929953154424659642346511713467245135646895479667873718039420431213553327195736717527472194842407203545601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (434767483519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434767483518 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (984523297407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984523297406 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114988330369 : Int) * 1 < (0 : Int) * 984523297407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114988330368 rfl
  have hBridge16 : q11EdgeS001G026082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G026082P03LogY) = N3.frac (114988330369) (984523297407) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114988330369) (984523297407))
  have hInt18 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114988330369 : Int) * (10027514920114230793348854991153128581998954053410708717105490954043248535869652230581169114030160830089152941844342797196 : Int) * (9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335 : Int) = (-1153047198414171813683911105590590521654832235106042245204954355247466058956555117411205238954359166560494794200165533737659214845324 : Int) * 984523297407 * 9981751770368328918154468220486653649192919400145800839022622415638504613131073648750073880587805694349532755450612087905 := rfl
  have hBridge22 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogH0) = N3.frac (-1153047198414171813683911105590590521654832235106042245204954355247466058956555117411205238954359166560494794200165533737659214845324) (9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1153047198414171813683911105590590521654832235106042245204954355247466058956555117411205238954359166560494794200165533737659214845324 : Int) * (9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335 : Int) = (-2306094396828343627367822211181181043309664470212084490409908710494932117913110234822410477908718333120989588400331067475318429690648 : Int) * 1 * 9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogH0)) = N3.frac (-2306094396828343627367822211181181043309664470212084490409908710494932117913110234822410477908718333120989588400331067475318429690648) (9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (829300583624376236910619320741124274891929953154424659642346511713467245135646895479667873718039420431213553327195736717527472194842407203545601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (816465745131420439866817156390574218144974776053665206983036665003026921749835462535665297958088643182149573348279982681652769457375754318752124918209556607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114988330369 : Int) * (5343738737447348484727661220646315759067227651438411234729867877886346286304238786056994953609675982637048571472057543617717581160961 : Int) * (816465745131420439866817156390574218144974776053665206983036665003026921749835462535665297958088643182149573348279982681652769457375754318752124918209556607 : Int) = (614467595347218659304935859432388360206313380464532009115599254014116136203888069576185246589035250966513648955528461477692736664276154033524609 : Int) * 984523297407 * 829300583624376236910619320741124274891929953154424659642346511713467245135646895479667873718039420431213553327195736717527472194842407203545601 := rfl
  have hBridge32 : ((-q11EdgeS001G026082P03LogY) * q11EdgeS001G026082P03LogP6) = N3.frac (614467595347218659304935859432388360206313380464532009115599254014116136203888069576185246589035250966513648955528461477692736664276154033524609) (816465745131420439866817156390574218144974776053665206983036665003026921749835462535665297958088643182149573348279982681652769457375754318752124918209556607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (984523297407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114988330369 : Int) * (-114988330369 : Int) * (969286123137152172923649 : Int) = (13222316121050287676161 : Int) * 984523297407 * 984523297407 := rfl
  have hBridge37 : (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) = N3.frac (13222316121050287676161) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G026082P03LogY ^ 2) = (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogY) := pow_two q11EdgeS001G026082P03LogY
  have hBridge39 : (q11EdgeS001G026082P03LogY ^ 2) = N3.frac (13222316121050287676161) (969286123137152172923649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 969286123137152172923649 - (13222316121050287676161 : Int) * 1) * (969286123137152172923649 : Int) = (956063807016101885247488 : Int) * 1 * 969286123137152172923649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G026082P03LogY ^ 2)) = N3.frac (956063807016101885247488) (969286123137152172923649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (816465745131420439866817156390574218144974776053665206983036665003026921749835462535665297958088643182149573348279982681652769457375754318752124918209556607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (969286123137152172923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (805328096581169851774222696780837956976633198348031367451626887409392506438466237943123225935571203377055858083482944304717142079599487730597124464269328384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (956063807016101885247488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (614467595347218659304935859432388360206313380464532009115599254014116136203888069576185246589035250966513648955528461477692736664276154033524609 : Int) * 969286123137152172923649 * (805328096581169851774222696780837956976633198348031367451626887409392506438466237943123225935571203377055858083482944304717142079599487730597124464269328384 : Int) = (614467595347218659304935859432388360206313380464532009115599254014116136203888069576185246589035250966513648955528461477692736664276154033524609 : Int) * 816465745131420439866817156390574218144974776053665206983036665003026921749835462535665297958088643182149573348279982681652769457375754318752124918209556607 * (956063807016101885247488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G026082P03LogY) * q11EdgeS001G026082P03LogP6) / ((1 : Rat) - (q11EdgeS001G026082P03LogY ^ 2))) = N3.frac (614467595347218659304935859432388360206313380464532009115599254014116136203888069576185246589035250966513648955528461477692736664276154033524609) (805328096581169851774222696780837956976633198348031367451626887409392506438466237943123225935571203377055858083482944304717142079599487730597124464269328384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (805328096581169851774222696780837956976633198348031367451626887409392506438466237943123225935571203377055858083482944304717142079599487730597124464269328384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (402664048290584925887111348390418978488316599174015683725813443704696253219233118971561612967785601688527929041741472152358571039799743865298562232134664192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (614467595347218659304935859432388360206313380464532009115599254014116136203888069576185246589035250966513648955528461477692736664276154033524609 : Int) * (402664048290584925887111348390418978488316599174015683725813443704696253219233118971561612967785601688527929041741472152358571039799743865298562232134664192 : Int) = (614467595347218659304935859432388360206313380464532009115599254014116136203888069576185246589035250966513648955528461477692736664276154033524609 : Int) * 1 * 805328096581169851774222696780837956976633198348031367451626887409392506438466237943123225935571203377055858083482944304717142079599487730597124464269328384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G026082P03LogY) * q11EdgeS001G026082P03LogP6) / ((1 : Rat) - (q11EdgeS001G026082P03LogY ^ 2)))) = N3.frac (614467595347218659304935859432388360206313380464532009115599254014116136203888069576185246589035250966513648955528461477692736664276154033524609) (402664048290584925887111348390418978488316599174015683725813443704696253219233118971561612967785601688527929041741472152358571039799743865298562232134664192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G026082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G026082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G026082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G026082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((869534967039 : Int) * 549755813888 - (434767483519 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G026082P03LogUp - q11EdgeS001G026082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869534967038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (434767483519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (869534967038 : Int) = (1 : Int) * 1099511627776 * (434767483519 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G026082P03LogUp - q11EdgeS001G026082P03LogDown) / q11EdgeS001G026082P03LogDown) = N3.frac (1) (869534967038) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (402664048290584925887111348390418978488316599174015683725813443704696253219233118971561612967785601688527929041741472152358571039799743865298562232134664192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2306094396828343627367822211181181043309664470212084490409908710494932117913110234822410477908718333120989588400331067475318429690648 : Int) * 402664048290584925887111348390418978488316599174015683725813443704696253219233118971561612967785601688527929041741472152358571039799743865298562232134664192 - (614467595347218659304935859432388360206313380464532009115599254014116136203888069576185246589035250966513648955528461477692736664276154033524609 : Int) * 9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335) * (14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720 : Int) = (-3307160082576817467686764457723148578006777144619166917378531814454482935097548429722222329561584367812852401204871440758784124889327313929540176189311999651 : Int) * 9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335 * 402664048290584925887111348390418978488316599174015683725813443704696253219233118971561612967785601688527929041741472152358571039799743865298562232134664192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P03LogY) * q11EdgeS001G026082P03LogP6) / ((1 : Rat) - (q11EdgeS001G026082P03LogY ^ 2))))) = N3.frac (-3307160082576817467686764457723148578006777144619166917378531814454482935097548429722222329561584367812852401204871440758784124889327313929540176189311999651) (14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G026082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1344036263482138863186731070867983269414051148518614666977259686438023458735767284775224347483872991475913764616103317769293783797549346474213569462272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3307160082576817467686764457723148578006777144619166917378531814454482935097548429722222329561584367812852401204871440758784124889327313929540176189311999651 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720) * (1344036263482138863186731070867983269414051148518614666977259686438023458735767284775224347483872991475913764616103317769293783797549346474213569462272000000000000000000000 : Int) = (1547834530106188299668940548309156761370239410387101122591059533192037937255189747110255518516388882810824895077493003950101611229562619564259024876101486279037068338208973 : Int) * 14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P03LogY) * q11EdgeS001G026082P03LogP6) / ((1 : Rat) - (q11EdgeS001G026082P03LogY ^ 2))))) + ((q11EdgeS001G026082P03LogK : Rat) * L2.lo)) = N3.frac (1547834530106188299668940548309156761370239410387101122591059533192037937255189747110255518516388882810824895077493003950101611229562619564259024876101486279037068338208973) (1344036263482138863186731070867983269414051148518614666977259686438023458735767284775224347483872991475913764616103317769293783797549346474213569462272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (402664048290584925887111348390418978488316599174015683725813443704696253219233118971561612967785601688527929041741472152358571039799743865298562232134664192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2306094396828343627367822211181181043309664470212084490409908710494932117913110234822410477908718333120989588400331067475318429690648 : Int) * 402664048290584925887111348390418978488316599174015683725813443704696253219233118971561612967785601688527929041741472152358571039799743865298562232134664192 + (614467595347218659304935859432388360206313380464532009115599254014116136203888069576185246589035250966513648955528461477692736664276154033524609 : Int) * 9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335) * (14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720 : Int) = (-3307160082533804736012459151571803067846509959404724980746014573816390987316560300187950164691251400551619933637215485331897132585888822363040845406965277021 : Int) * 9827267166861187061421790077404111760938562432108324318599259419712732245034385499361589640951170829595613176405991164920683542562335 * 402664048290584925887111348390418978488316599174015683725813443704696253219233118971561612967785601688527929041741472152358571039799743865298562232134664192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P03LogY) * q11EdgeS001G026082P03LogP6) / ((1 : Rat) - (q11EdgeS001G026082P03LogY ^ 2))))) = N3.frac (-3307160082533804736012459151571803067846509959404724980746014573816390987316560300187950164691251400551619933637215485331897132585888822363040845406965277021) (14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869534967038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3307160082533804736012459151571803067846509959404724980746014573816390987316560300187950164691251400551619933637215485331897132585888822363040845406965277021 : Int) * 869534967038 + (1 : Int) * 14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720) * (14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720 : Int) = (-3307160082517596944233621376185993814095126419466487503916129336077736790681365629068374864551008972499220191795542903892768654811117899515320914706269151581 : Int) * 14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720 * 869534967038 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P03LogY) * q11EdgeS001G026082P03LogP6) / ((1 : Rat) - (q11EdgeS001G026082P03LogY ^ 2))))) + ((q11EdgeS001G026082P03LogUp - q11EdgeS001G026082P03LogDown) / q11EdgeS001G026082P03LogDown)) = N3.frac (-3307160082517596944233621376185993814095126419466487503916129336077736790681365629068374864551008972499220191795542903892768654811117899515320914706269151581) (14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G026082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1344036263482138863186731070867983269414051148518614666977259686438023458735767284775224347483872991475913764616103317769293783797549346474213569462272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3307160082517596944233621376185993814095126419466487503916129336077736790681365629068374864551008972499220191795542903892768654811117899515320914706269151581 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720) * (1344036263482138863186731070867983269414051148518614666977259686438023458735767284775224347483872991475913764616103317769293783797549346474213569462272000000000000000000000 : Int) = (1547834530111836008893768273234912806590018283786836453359319024189250084231373613774491225106652412935645749485478074081805219276202187651348979391160845842919028191977267 : Int) * 14093241690170472406048897193664664247091080971090548930403470529664368862673159164004656453872496059098477516460951525332549986392991035285449678124713246720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P03LogY) * q11EdgeS001G026082P03LogP6) / ((1 : Rat) - (q11EdgeS001G026082P03LogY ^ 2))))) + ((q11EdgeS001G026082P03LogUp - q11EdgeS001G026082P03LogDown) / q11EdgeS001G026082P03LogDown)) + ((q11EdgeS001G026082P03LogK : Rat) * L2.hi)) = N3.frac (1547834530111836008893768273234912806590018283786836453359319024189250084231373613774491225106652412935645749485478074081805219276202187651348979391160845842919028191977267) (1344036263482138863186731070867983269414051148518614666977259686438023458735767284775224347483872991475913764616103317769293783797549346474213569462272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1344036263482138863186731070867983269414051148518614666977259686438023458735767284775224347483872991475913764616103317769293783797549346474213569462272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1266232251290 : Int) * 1344036263482138863186731070867983269414051148518614666977259686438023458735767284775224347483872991475913764616103317769293783797549346474213569462272000000000000000000000 ≤ (1547834530106188299668940548309156761370239410387101122591059533192037937255189747110255518516388882810824895077493003950101611229562619564259024876101486279037068338208973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566868062426716659811925567939745369612439335383642131122408381376006102479970177915904107786920680211095788177091752243282078709392280341352621306096354387099199679234048 rfl
  have hInt115 : (1547834530106188299668940548309156761370239410387101122591059533192037937255189747110255518516388882810824895077493003950101611229562619564259024876101486279037068338208973 : Int) * 1099511627776 < ((1266232251290 : Int)+1) * 1344036263482138863186731070867983269414051148518614666977259686438023458735767284775224347483872991475913764616103317769293783797549346474213569462272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 777168201055422203374805502928237899801611813134972535854851305062017356255797106859320239696952311264817976439011565526011705088157066132860948156175645612900800320765951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P03LogY) * q11EdgeS001G026082P03LogP6) / ((1 : Rat) - (q11EdgeS001G026082P03LogY ^ 2))))) + ((q11EdgeS001G026082P03LogK : Rat) * L2.lo))) = N3.frac (1266232251290) 1099511627776 := root129_rdn_cert (1266232251290 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1344036263482138863186731070867983269414051148518614666977259686438023458735767284775224347483872991475913764616103317769293783797549346474213569462272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1266232251296 : Int)-1) * 1344036263482138863186731070867983269414051148518614666977259686438023458735767284775224347483872991475913764616103317769293783797549346474213569462272000000000000000000000 < (1547834530111836008893768273234912806590018283786836453359319024189250084231373613774491225106652412935645749485478074081805219276202187651348979391160845842919028191977267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56408708011885330171068240671161785060604253377338376942055148969568349464678750041967050717345813346296237911527950729776393927503967761001913342663490724959063157768191 rfl
  have hInt119 : (1547834530111836008893768273234912806590018283786836453359319024189250084231373613774491225106652412935645749485478074081805219276202187651348979391160845842919028191977267 : Int) * 1099511627776 ≤ (1266232251296 : Int) * 1344036263482138863186731070867983269414051148518614666977259686438023458735767284775224347483872991475913764616103317769293783797549346474213569462272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1287627555470253533015662830196821484353446895141276290035204537468455109271088534733257296766527178129617526704575367039517389870045378713211656119608509275040936842231808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P03LogY) * q11EdgeS001G026082P03LogP6) / ((1 : Rat) - (q11EdgeS001G026082P03LogY ^ 2))))) + ((q11EdgeS001G026082P03LogUp - q11EdgeS001G026082P03LogDown) / q11EdgeS001G026082P03LogDown)) + ((q11EdgeS001G026082P03LogK : Rat) * L2.hi))) = N3.frac (1266232251296) 1099511627776 := root129_rup_cert (1266232251296 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G026082P03LogPositive.lo = N3.frac (633116125645) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G026082P03LogPositive.hi = N3.frac (39569757853) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1266232251290 : Int) * 549755813888 = (633116125645 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P03LogY) * q11EdgeS001G026082P03LogP6) / ((1 : Rat) - (q11EdgeS001G026082P03LogY ^ 2))))) + ((q11EdgeS001G026082P03LogK : Rat) * L2.lo))) = q11EdgeS001G026082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1266232251296 : Int) * 34359738368 = (39569757853 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G026082P03LogY * q11EdgeS001G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P03LogY) * q11EdgeS001G026082P03LogP6) / ((1 : Rat) - (q11EdgeS001G026082P03LogY ^ 2))))) + ((q11EdgeS001G026082P03LogUp - q11EdgeS001G026082P03LogDown) / q11EdgeS001G026082P03LogDown)) + ((q11EdgeS001G026082P03LogK : Rat) * L2.hi))) = q11EdgeS001G026082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G026082P03LogValue : QI := ⟨((633116125645 : Rat) / 549755813888), ((39569757853 : Rat) / 34359738368)⟩
theorem q11EdgeS001G026082P03LogValue_exact : logI q11EdgeS001G026082P03LogArgument = q11EdgeS001G026082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082P03LogArgument q11EdgeS001G026082P03LogK q11EdgeS001G026082P03LogPositive q11EdgeS001G026082P03LogValue q11EdgeS001G026082P03LogK_exact q11EdgeS001G026082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P03LogArgument = N3.frac (4968529274219736936682332625995140120907921) (1570654406387316123692766985255411501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570654406387316123692766985255411501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570654406387316123692766985255411501562499 rfl
  have hInt7 : (0 : Int) * 1570654406387316123692766985255411501562500 < (4968529274219736936682332625995140120907921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4968529274219736936682332625995140120907920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P03LogPositive.lo = N3.frac (633116125645) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G026082P03LogPositive.hi = N3.frac (39569757853) (34359738368) := rfl
  have hBridge11 : q11EdgeS001G026082P03LogValue.lo = N3.frac (633116125645) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G026082P03LogValue.hi = N3.frac (39569757853) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (633116125645 : Int) * 549755813888 = (633116125645 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G026082P03LogPositive.lo = q11EdgeS001G026082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39569757853 : Int) * 34359738368 = (39569757853 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS001G026082P03LogPositive.hi = q11EdgeS001G026082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082P03AtanMagnitude : Rat := ((741408257352532339613 : Rat) / 48709384887500000000)
def q11EdgeS001G026082P03AtanReduced : Rat := ((48709384887500000000 : Rat) / 741408257352532339613)
def q11EdgeS001G026082P03AtanRatio : Rat := ((48709384887500000000 : Rat) / 741408257352532339613)
def q11EdgeS001G026082P03AtanDown : Rat := ((2257382089 : Rat) / 34359738368)
def q11EdgeS001G026082P03AtanUp : Rat := ((72236226849 : Rat) / 1099511627776)
def q11EdgeS001G026082P03AtanIndex : Nat := 0
theorem q11EdgeS001G026082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082P03AtanArgument = q11EdgeS001G026082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082P03AtanArgument = N3.frac (741408257352532339613) (48709384887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48709384887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48709384887499999999 rfl
  have hInt5 : (0 : Int) * 48709384887500000000 ≤ (741408257352532339613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741408257352532339613 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082P03AtanMagnitude = N3.frac (741408257352532339613) (48709384887500000000) := rfl
  have hInt8 : (48709384887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48709384887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (741408257352532339613 : Int) * 48709384887500000000 = (741408257352532339613 : Int) * 48709384887500000000 := rfl
  have hBridge11 : q11EdgeS001G026082P03AtanArgument = q11EdgeS001G026082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082P03AtanMagnitude = q11EdgeS001G026082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G026082P03AtanMagnitude = N3.frac (741408257352532339613) (48709384887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48709384887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48709384887499999999 rfl
  have hInt5 : (1 : Int) * 48709384887500000000 < (741408257352532339613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692698872465032339612 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48709384887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (741408257352532339613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (741408257352532339613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48709384887500000000 * (741408257352532339613 : Int) = (48709384887500000000 : Int) * 1 * (741408257352532339613 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082P03AtanMagnitude) = N3.frac (48709384887500000000) (741408257352532339613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082P03AtanReduced = N3.frac (48709384887500000000) (741408257352532339613) := rfl
  have hInt14 : (741408257352532339613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (741408257352532339613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48709384887500000000 : Int) * 741408257352532339613 = (48709384887500000000 : Int) * 741408257352532339613 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082P03AtanMagnitude) = q11EdgeS001G026082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082P03AtanIndex_exact : atIdx q11EdgeS001G026082P03AtanReduced = q11EdgeS001G026082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G026082P03AtanReduced = N3.frac (48709384887500000000) (741408257352532339613) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (741408257352532339613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741408257352532339612 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (48709384887500000000 : Int) * 8 < (1 : Int) * 741408257352532339613 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351733178252532339612 rfl
  have hBridge13 : q11EdgeS001G026082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082P03AtanIndex]
theorem q11EdgeS001G026082P03AtanRatio_exact : (q11EdgeS001G026082P03AtanReduced - (q11EdgeS001G026082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082P03AtanReduced * ((q11EdgeS001G026082P03AtanIndex : Rat) / 4)) = q11EdgeS001G026082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G026082P03AtanReduced = N3.frac (48709384887500000000) (741408257352532339613) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (741408257352532339613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (741408257352532339613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48709384887500000000 : Int) * 1 - (0 : Int) * 741408257352532339613) * (741408257352532339613 : Int) = (48709384887500000000 : Int) * 741408257352532339613 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082P03AtanReduced - ((q11EdgeS001G026082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (48709384887500000000) (741408257352532339613) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (741408257352532339613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48709384887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 741408257352532339613 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082P03AtanReduced * ((q11EdgeS001G026082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082P03AtanReduced * ((q11EdgeS001G026082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (741408257352532339613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (741408257352532339613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (48709384887500000000 : Int) * 1 * (741408257352532339613 : Int) = (48709384887500000000 : Int) * 741408257352532339613 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P03AtanReduced - ((q11EdgeS001G026082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P03AtanReduced * ((q11EdgeS001G026082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (48709384887500000000) (741408257352532339613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082P03AtanRatio = N3.frac (48709384887500000000) (741408257352532339613) := rfl
  have hInt35 : (741408257352532339613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (741408257352532339613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (48709384887500000000 : Int) * 741408257352532339613 = (48709384887500000000 : Int) * 741408257352532339613 := rfl
  have hBridge38 : ((q11EdgeS001G026082P03AtanReduced - ((q11EdgeS001G026082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P03AtanReduced * ((q11EdgeS001G026082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082P03AtanDown_exact : rdn q11EdgeS001G026082P03AtanRatio = q11EdgeS001G026082P03AtanDown := by
  have hBridge1 : q11EdgeS001G026082P03AtanRatio = N3.frac (48709384887500000000) (741408257352532339613) := rfl
  have hInt2 : 0 < (741408257352532339613 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72236226848 : Int) * 741408257352532339613 ≤ (48709384887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524929643659155470176 rfl
  have hInt4 : (48709384887500000000 : Int) * 1099511627776 < ((72236226848 : Int)+1) * 741408257352532339613 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216478613693376869436 rfl
  have hBridge5 : (rdn q11EdgeS001G026082P03AtanRatio) = N3.frac (72236226848) 1099511627776 := root129_rdn_cert (72236226848 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72236226848 : Int) * 34359738368 = (2257382089 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082P03AtanRatio) = q11EdgeS001G026082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082P03AtanUp_exact : rup q11EdgeS001G026082P03AtanRatio = q11EdgeS001G026082P03AtanUp := by
  have hBridge1 : q11EdgeS001G026082P03AtanRatio = N3.frac (48709384887500000000) (741408257352532339613) := rfl
  have hInt2 : 0 < (741408257352532339613 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72236226849 : Int)-1) * 741408257352532339613 < (48709384887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524929643659155470175 rfl
  have hInt4 : (48709384887500000000 : Int) * 1099511627776 ≤ (72236226849 : Int) * 741408257352532339613 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216478613693376869437 rfl
  have hBridge5 : (rup q11EdgeS001G026082P03AtanRatio) = N3.frac (72236226849) 1099511627776 := root129_rup_cert (72236226849 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P03AtanUp = N3.frac (72236226849) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72236226849 : Int) * 1099511627776 = (72236226849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082P03AtanRatio) = q11EdgeS001G026082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082P03AtanH0 : Rat := ((7935568415737196221443078333778631057781353800741173029783120851186462828060162876116227843992897719800613397 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS001G026082P03AtanH1 : Rat := ((2237989538338792646522056811855649874474985478835765115482153887631250603563078125707003 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS001G026082P03AtanH2 : Rat := ((1136830695484663940165039748551354038333497706987002403152844117237 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS001G026082P03AtanH3 : Rat := ((137524262678235641101106415492441513014967199 : Rat) / (693 * 2 ^ 140))
def q11EdgeS001G026082P03AtanH4 : Rat := ((12940645862829882302375 : Rat) / (99 * 2 ^ 70))
def q11EdgeS001G026082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P03AtanP1 : Rat := ((5095773895738003921 : Rat) / (1 * 2 ^ 70))
def q11EdgeS001G026082P03AtanP2 : Rat := ((25966911596484873255623534377411374241 : Rat) / (1 * 2 ^ 140))
def q11EdgeS001G026082P03AtanP3 : Rat := ((132321510266304073472856274707886162203771126714856398961 : Rat) / (1 * 2 ^ 210))
def q11EdgeS001G026082P03AtanP4 : Rat := ((674280497859660589144317156144635073793585695396327439001320794480158326081 : Rat) / (1 * 2 ^ 280))
def q11EdgeS001G026082P03AtanP5 : Rat := ((3435980959398483454996193374400146349441062532619817630387136674015513964015649456843574563601 : Rat) / (1 * 2 ^ 350))
def q11EdgeS001G026082P03AtanP6 : Rat := ((17508982079155614313076432112881044802042843323647992948067145620776016496225263993928218564196071307488401879521 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS001G026082P03AtanH6_exact : hsum (-q11EdgeS001G026082P03AtanDown ^ 2) 6 0 = q11EdgeS001G026082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge8 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (-5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082P03AtanH5_exact : hsum (-q11EdgeS001G026082P03AtanDown ^ 2) 5 1 = q11EdgeS001G026082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge8 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (-5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5095773895738003921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH6)) = q11EdgeS001G026082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P03AtanDown ^ 2) 5 0 q11EdgeS001G026082P03AtanH6 q11EdgeS001G026082P03AtanH5 q11EdgeS001G026082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_58f063e4342b9bde : q11EdgeS001G026082P03AtanH4 = N3.frac (12940645862829882302375) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanH4_exact : hsum (-q11EdgeS001G026082P03AtanDown ^ 2) 4 2 = q11EdgeS001G026082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge8 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (-5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P03AtanH4 = N3.frac (12940645862829882302375) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_58f063e4342b9bde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5095773895738003921 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-5095773895738003921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH5) = N3.frac (-5095773895738003921) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-5095773895738003921 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12940645862829882302375 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH5)) = N3.frac (12940645862829882302375) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12940645862829882302375 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12940645862829882302375 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH5)) = q11EdgeS001G026082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P03AtanDown ^ 2) 4 1 q11EdgeS001G026082P03AtanH5 q11EdgeS001G026082P03AtanH4 q11EdgeS001G026082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e99fa714cc811fa5 : q11EdgeS001G026082P03AtanH3 = N3.frac (137524262678235641101106415492441513014967199) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanH3_exact : hsum (-q11EdgeS001G026082P03AtanDown ^ 2) 3 3 = q11EdgeS001G026082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge8 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (-5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P03AtanH3 = N3.frac (137524262678235641101106415492441513014967199) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_e99fa714cc811fa5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P03AtanH4 = N3.frac (12940645862829882302375) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_58f063e4342b9bde
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5095773895738003921 : Int) * (12940645862829882302375 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-65942605381798512449405902795746257612375 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH4) = N3.frac (-65942605381798512449405902795746257612375) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-65942605381798512449405902795746257612375 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137524262678235641101106415492441513014967199 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH4)) = N3.frac (137524262678235641101106415492441513014967199) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137524262678235641101106415492441513014967199 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137524262678235641101106415492441513014967199 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH4)) = q11EdgeS001G026082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P03AtanDown ^ 2) 3 2 q11EdgeS001G026082P03AtanH4 q11EdgeS001G026082P03AtanH3 q11EdgeS001G026082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cea93bbf5edf0b00 : q11EdgeS001G026082P03AtanH2 = N3.frac (1136830695484663940165039748551354038333497706987002403152844117237) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanH2_exact : hsum (-q11EdgeS001G026082P03AtanDown ^ 2) 2 4 = q11EdgeS001G026082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge8 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (-5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P03AtanH2 = N3.frac (1136830695484663940165039748551354038333497706987002403152844117237) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_cea93bbf5edf0b00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P03AtanH3 = N3.frac (137524262678235641101106415492441513014967199) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_e99fa714cc811fa5
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5095773895738003921 : Int) * (137524262678235641101106415492441513014967199 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-700792547786369409670778992177972323907649579413688429548387279 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH3) = N3.frac (-700792547786369409670778992177972323907649579413688429548387279) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-700792547786369409670778992177972323907649579413688429548387279 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1136830695484663940165039748551354038333497706987002403152844117237 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH3)) = N3.frac (1136830695484663940165039748551354038333497706987002403152844117237) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1136830695484663940165039748551354038333497706987002403152844117237 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1136830695484663940165039748551354038333497706987002403152844117237 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH3)) = q11EdgeS001G026082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P03AtanDown ^ 2) 2 3 q11EdgeS001G026082P03AtanH3 q11EdgeS001G026082P03AtanH2 q11EdgeS001G026082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4623dbbdd9ed4c08 : q11EdgeS001G026082P03AtanH1 = N3.frac (2237989538338792646522056811855649874474985478835765115482153887631250603563078125707003) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanH1_exact : hsum (-q11EdgeS001G026082P03AtanDown ^ 2) 1 5 = q11EdgeS001G026082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge8 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (-5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P03AtanH1 = N3.frac (2237989538338792646522056811855649874474985478835765115482153887631250603563078125707003) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_4623dbbdd9ed4c08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P03AtanH2 = N3.frac (1136830695484663940165039748551354038333497706987002403152844117237) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_cea93bbf5edf0b00
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5095773895738003921 : Int) * (1136830695484663940165039748551354038333497706987002403152844117237 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-5793032181924430389921690525514462696994420269456031563689445617183845848937689686277 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH2) = N3.frac (-5793032181924430389921690525514462696994420269456031563689445617183845848937689686277) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-5793032181924430389921690525514462696994420269456031563689445617183845848937689686277 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2237989538338792646522056811855649874474985478835765115482153887631250603563078125707003 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH2)) = N3.frac (2237989538338792646522056811855649874474985478835765115482153887631250603563078125707003) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2237989538338792646522056811855649874474985478835765115482153887631250603563078125707003 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2237989538338792646522056811855649874474985478835765115482153887631250603563078125707003 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH2)) = q11EdgeS001G026082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P03AtanDown ^ 2) 1 4 q11EdgeS001G026082P03AtanH2 q11EdgeS001G026082P03AtanH1 q11EdgeS001G026082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_80e3fa579d9a0f05 : q11EdgeS001G026082P03AtanH0 = N3.frac (7935568415737196221443078333778631057781353800741173029783120851186462828060162876116227843992897719800613397) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanH0_exact : hsum (-q11EdgeS001G026082P03AtanDown ^ 2) 0 6 = q11EdgeS001G026082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge8 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (-5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P03AtanH0 = N3.frac (7935568415737196221443078333778631057781353800741173029783120851186462828060162876116227843992897719800613397) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_80e3fa579d9a0f05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P03AtanH1 = N3.frac (2237989538338792646522056811855649874474985478835765115482153887631250603563078125707003) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_4623dbbdd9ed4c08
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5095773895738003921 : Int) * (2237989538338792646522056811855649874474985478835765115482153887631250603563078125707003 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-11404288668401566288416068443100192078743886726921063967624477289224937586436983846386442533687784111158763 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH1) = N3.frac (-11404288668401566288416068443100192078743886726921063967624477289224937586436983846386442533687784111158763) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-11404288668401566288416068443100192078743886726921063967624477289224937586436983846386442533687784111158763 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7935568415737196221443078333778631057781353800741173029783120851186462828060162876116227843992897719800613397 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH1)) = N3.frac (7935568415737196221443078333778631057781353800741173029783120851186462828060162876116227843992897719800613397) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7935568415737196221443078333778631057781353800741173029783120851186462828060162876116227843992897719800613397 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7935568415737196221443078333778631057781353800741173029783120851186462828060162876116227843992897719800613397 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P03AtanDown ^ 2)) * q11EdgeS001G026082P03AtanH1)) = q11EdgeS001G026082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P03AtanDown ^ 2) 0 5 q11EdgeS001G026082P03AtanH1 q11EdgeS001G026082P03AtanH0 q11EdgeS001G026082P03AtanH1_exact hBridge33
theorem q11EdgeS001G026082P03AtanP0_exact : (q11EdgeS001G026082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G026082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5e6e8399c8034d86 : q11EdgeS001G026082P03AtanP1 = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanP1_exact : (q11EdgeS001G026082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G026082P03AtanP1 = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_5e6e8399c8034d86
  have hBridge2 : q11EdgeS001G026082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge10 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5095773895738003921 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P03AtanP0 * (q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5095773895738003921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (5095773895738003921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P03AtanP0 * (q11EdgeS001G026082P03AtanDown ^ 2)) = q11EdgeS001G026082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P03AtanDown ^ 2) 0 q11EdgeS001G026082P03AtanP0 q11EdgeS001G026082P03AtanP1 q11EdgeS001G026082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c4f2ceb86b3511e2 : q11EdgeS001G026082P03AtanP2 = N3.frac (25966911596484873255623534377411374241) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanP2_exact : (q11EdgeS001G026082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G026082P03AtanP2 = N3.frac (25966911596484873255623534377411374241) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_c4f2ceb86b3511e2
  have hBridge2 : q11EdgeS001G026082P03AtanP1 = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_5e6e8399c8034d86
  have hBridge3 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge10 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5095773895738003921 : Int) * (5095773895738003921 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (25966911596484873255623534377411374241 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P03AtanP1 * (q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (25966911596484873255623534377411374241) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25966911596484873255623534377411374241 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (25966911596484873255623534377411374241 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P03AtanP1 * (q11EdgeS001G026082P03AtanDown ^ 2)) = q11EdgeS001G026082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P03AtanDown ^ 2) 1 q11EdgeS001G026082P03AtanP1 q11EdgeS001G026082P03AtanP2 q11EdgeS001G026082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4f4c3ccf6fa39014 : q11EdgeS001G026082P03AtanP3 = N3.frac (132321510266304073472856274707886162203771126714856398961) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanP3_exact : (q11EdgeS001G026082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G026082P03AtanP3 = N3.frac (132321510266304073472856274707886162203771126714856398961) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4f4c3ccf6fa39014
  have hBridge2 : q11EdgeS001G026082P03AtanP2 = N3.frac (25966911596484873255623534377411374241) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_c4f2ceb86b3511e2
  have hBridge3 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge10 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25966911596484873255623534377411374241 : Int) * (5095773895738003921 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (132321510266304073472856274707886162203771126714856398961 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P03AtanP2 * (q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (132321510266304073472856274707886162203771126714856398961) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132321510266304073472856274707886162203771126714856398961 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (132321510266304073472856274707886162203771126714856398961 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P03AtanP2 * (q11EdgeS001G026082P03AtanDown ^ 2)) = q11EdgeS001G026082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P03AtanDown ^ 2) 2 q11EdgeS001G026082P03AtanP2 q11EdgeS001G026082P03AtanP3 q11EdgeS001G026082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_527bd5fcc26cf989 : q11EdgeS001G026082P03AtanP4 = N3.frac (674280497859660589144317156144635073793585695396327439001320794480158326081) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanP4_exact : (q11EdgeS001G026082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G026082P03AtanP4 = N3.frac (674280497859660589144317156144635073793585695396327439001320794480158326081) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_527bd5fcc26cf989
  have hBridge2 : q11EdgeS001G026082P03AtanP3 = N3.frac (132321510266304073472856274707886162203771126714856398961) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4f4c3ccf6fa39014
  have hBridge3 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge10 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132321510266304073472856274707886162203771126714856398961 : Int) * (5095773895738003921 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (674280497859660589144317156144635073793585695396327439001320794480158326081 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P03AtanP3 * (q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (674280497859660589144317156144635073793585695396327439001320794480158326081) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (674280497859660589144317156144635073793585695396327439001320794480158326081 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (674280497859660589144317156144635073793585695396327439001320794480158326081 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P03AtanP3 * (q11EdgeS001G026082P03AtanDown ^ 2)) = q11EdgeS001G026082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P03AtanDown ^ 2) 3 q11EdgeS001G026082P03AtanP3 q11EdgeS001G026082P03AtanP4 q11EdgeS001G026082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7ee18890704d625c : q11EdgeS001G026082P03AtanP5 = N3.frac (3435980959398483454996193374400146349441062532619817630387136674015513964015649456843574563601) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanP5_exact : (q11EdgeS001G026082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G026082P03AtanP5 = N3.frac (3435980959398483454996193374400146349441062532619817630387136674015513964015649456843574563601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_7ee18890704d625c
  have hBridge2 : q11EdgeS001G026082P03AtanP4 = N3.frac (674280497859660589144317156144635073793585695396327439001320794480158326081) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_527bd5fcc26cf989
  have hBridge3 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge10 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (674280497859660589144317156144635073793585695396327439001320794480158326081 : Int) * (5095773895738003921 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (3435980959398483454996193374400146349441062532619817630387136674015513964015649456843574563601 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P03AtanP4 * (q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (3435980959398483454996193374400146349441062532619817630387136674015513964015649456843574563601) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3435980959398483454996193374400146349441062532619817630387136674015513964015649456843574563601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (3435980959398483454996193374400146349441062532619817630387136674015513964015649456843574563601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P03AtanP4 * (q11EdgeS001G026082P03AtanDown ^ 2)) = q11EdgeS001G026082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P03AtanDown ^ 2) 4 q11EdgeS001G026082P03AtanP4 q11EdgeS001G026082P03AtanP5 q11EdgeS001G026082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_57260e1d51481fe4 : q11EdgeS001G026082P03AtanP6 = N3.frac (17508982079155614313076432112881044802042843323647992948067145620776016496225263993928218564196071307488401879521) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanP6_exact : (q11EdgeS001G026082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G026082P03AtanP6 = N3.frac (17508982079155614313076432112881044802042843323647992948067145620776016496225263993928218564196071307488401879521) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_57260e1d51481fe4
  have hBridge2 : q11EdgeS001G026082P03AtanP5 = N3.frac (3435980959398483454996193374400146349441062532619817630387136674015513964015649456843574563601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_7ee18890704d625c
  have hBridge3 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2257382089 : Int) * (2257382089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5095773895738003921 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P03AtanDown ^ 2) = (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanDown) := pow_two q11EdgeS001G026082P03AtanDown
  have hBridge10 : (q11EdgeS001G026082P03AtanDown ^ 2) = N3.frac (5095773895738003921) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3435980959398483454996193374400146349441062532619817630387136674015513964015649456843574563601 : Int) * (5095773895738003921 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (17508982079155614313076432112881044802042843323647992948067145620776016496225263993928218564196071307488401879521 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P03AtanP5 * (q11EdgeS001G026082P03AtanDown ^ 2)) = N3.frac (17508982079155614313076432112881044802042843323647992948067145620776016496225263993928218564196071307488401879521) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17508982079155614313076432112881044802042843323647992948067145620776016496225263993928218564196071307488401879521 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (17508982079155614313076432112881044802042843323647992948067145620776016496225263993928218564196071307488401879521 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P03AtanP5 * (q11EdgeS001G026082P03AtanDown ^ 2)) = q11EdgeS001G026082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P03AtanDown ^ 2) 5 q11EdgeS001G026082P03AtanP5 q11EdgeS001G026082P03AtanP6 q11EdgeS001G026082P03AtanP5_exact hBridge19
def q11EdgeS001G026082P03AtanSeries : QI := ⟨((274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911 : Rat) / (45045 * 2 ^ 455)), ((274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS001G026082P03AtanShifted : QI := ⟨((274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911 : Rat) / (45045 * 2 ^ 455)), ((274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS001G026082P03AtanPositive : QI := ⟨((120314132226781332442140216951375816385110722145409492043022148063837968035041762781344941124977751696376805640445447255003281394930887365847707528420536851 : Rat) / (859165191650390625 * 2 ^ 455)), ((120314132226854036070453116899197694178594292432411540978142038985141078240999185417231311011228755340973225644786393579638105332332149231313640037336075757 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS001G026082P03AtanValue : QI := ⟨((1654976261795 : Rat) / 1099511627776), ((1654976261797 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d72e31863d9175d0 : q11EdgeS001G026082P03AtanSeries.lo = N3.frac (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dfeb40e10e039874 : q11EdgeS001G026082P03AtanSeries.hi = N3.frac (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanSeries_exact : atser q11EdgeS001G026082P03AtanRatio = q11EdgeS001G026082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082P03AtanRatio q11EdgeS001G026082P03AtanDown q11EdgeS001G026082P03AtanUp q11EdgeS001G026082P03AtanH0 q11EdgeS001G026082P03AtanP6 q11EdgeS001G026082P03AtanSeries
    q11EdgeS001G026082P03AtanDown_exact q11EdgeS001G026082P03AtanUp_exact q11EdgeS001G026082P03AtanH0_exact q11EdgeS001G026082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P03AtanDown = N3.frac (2257382089) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G026082P03AtanUp = N3.frac (72236226849) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082P03AtanH0 = N3.frac (7935568415737196221443078333778631057781353800741173029783120851186462828060162876116227843992897719800613397) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_80e3fa579d9a0f05
  have hBridge7 : q11EdgeS001G026082P03AtanP6 = N3.frac (17508982079155614313076432112881044802042843323647992948067145620776016496225263993928218564196071307488401879521) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_57260e1d51481fe4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (2257382089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2257382089 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2257382089 : Int) * (7935568415737196221443078333778631057781353800741173029783120851186462828060162876116227843992897719800613397 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (17913610007719252481364082763695845440774752147965198922282280563990755587327298290967498617272653555886845333601246333 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanH0) = N3.frac (17913610007719252481364082763695845440774752147965198922282280563990755587327298290967498617272653555886845333601246333) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2257382089 : Int) * (17508982079155614313076432112881044802042843323647992948067145620776016496225263993928218564196071307488401879521 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (39524462542107863994130776339642096723738065129436209421765081693694565919347447049190165338493508053691129978064641299369 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanP6) = N3.frac (39524462542107863994130776339642096723738065129436209421765081693694565919347447049190165338493508053691129978064641299369) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (39524462542107863994130776339642096723738065129436209421765081693694565919347447049190165338493508053691129978064641299369 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (39524462542107863994130776339642096723738065129436209421765081693694565919347447049190165338493508053691129978064641299369 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanP6) / (13 : Rat)) = N3.frac (39524462542107863994130776339642096723738065129436209421765081693694565919347447049190165338493508053691129978064641299369) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((17913610007719252481364082763695845440774752147965198922282280563990755587327298290967498617272653555886845333601246333 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (39524462542107863994130776339642096723738065129436209421765081693694565919347447049190165338493508053691129978064641299369 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanH0) - ((q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanP6) / (13 : Rat))) = N3.frac (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((17913610007719252481364082763695845440774752147965198922282280563990755587327298290967498617272653555886845333601246333 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (39524462542107863994130776339642096723738065129436209421765081693694565919347447049190165338493508053691129978064641299369 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (274932552334867981211049093154710146798676672521984643996238407591775946557810601390790208222234622263585041775879583797053966037151696788081 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanH0) + ((q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanP6) / (13 : Rat))) = N3.frac (274932552334867981211049093154710146798676672521984643996238407591775946557810601390790208222234622263585041775879583797053966037151696788081) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((72236226849 : Int) * 34359738368 - (2257382089 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS001G026082P03AtanUp - q11EdgeS001G026082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((274932552334867981211049093154710146798676672521984643996238407591775946557810601390790208222234622263585041775879583797053966037151696788081 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanH0) + ((q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P03AtanUp - q11EdgeS001G026082P03AtanDown)) = N3.frac (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082P03AtanSeries.lo = N3.frac (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d72e31863d9175d0
  have hBridge52 : q11EdgeS001G026082P03AtanSeries.hi = N3.frac (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dfeb40e10e039874
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanH0) - ((q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanP6) / (13 : Rat))) = q11EdgeS001G026082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanH0) + ((q11EdgeS001G026082P03AtanDown * q11EdgeS001G026082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P03AtanUp - q11EdgeS001G026082P03AtanDown)) = q11EdgeS001G026082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e60add5ae456c658 : q11EdgeS001G026082P03AtanShifted.lo = N3.frac (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5e2ba8ca2a168de : q11EdgeS001G026082P03AtanShifted.hi = N3.frac (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanShifted_exact : atanS q11EdgeS001G026082P03AtanReduced = q11EdgeS001G026082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082P03AtanReduced q11EdgeS001G026082P03AtanRatio q11EdgeS001G026082P03AtanIndex q11EdgeS001G026082P03AtanSeries q11EdgeS001G026082P03AtanShifted
    q11EdgeS001G026082P03AtanIndex_exact q11EdgeS001G026082P03AtanRatio_exact q11EdgeS001G026082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P03AtanSeries.lo = N3.frac (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d72e31863d9175d0
  have hBridge5 : q11EdgeS001G026082P03AtanSeries.hi = N3.frac (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dfeb40e10e039874
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082P03AtanSeries.lo) = N3.frac (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082P03AtanSeries.hi) = N3.frac (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082P03AtanShifted.lo = N3.frac (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e60add5ae456c658
  have hBridge17 : q11EdgeS001G026082P03AtanShifted.hi = N3.frac (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b5e2ba8ca2a168de
  have hInt18 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082P03AtanSeries.lo) = q11EdgeS001G026082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082P03AtanSeries.hi) = q11EdgeS001G026082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_67151b54dd71b160 : q11EdgeS001G026082P03AtanPositive.lo = N3.frac (120314132226781332442140216951375816385110722145409492043022148063837968035041762781344941124977751696376805640445447255003281394930887365847707528420536851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6df02878064a3988 : q11EdgeS001G026082P03AtanPositive.hi = N3.frac (120314132226854036070453116899197694178594292432411540978142038985141078240999185417231311011228755340973225644786393579638105332332149231313640037336075757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G026082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P03AtanPositive_exact : atanP q11EdgeS001G026082P03AtanMagnitude = q11EdgeS001G026082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082P03AtanMagnitude q11EdgeS001G026082P03AtanReduced q11EdgeS001G026082P03AtanShifted q11EdgeS001G026082P03AtanPositive
    q11EdgeS001G026082P03AtanReduced_exact q11EdgeS001G026082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P03AtanMagnitude = N3.frac (741408257352532339613) (48709384887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48709384887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48709384887499999999 rfl
  have hInt7 : (1 : Int) * 48709384887500000000 < (741408257352532339613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692698872465032339612 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082P03AtanShifted.lo = N3.frac (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e60add5ae456c658
  have hBridge24 : q11EdgeS001G026082P03AtanShifted.hi = N3.frac (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b5e2ba8ca2a168de
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (274932552338679471273661156916603142005119702472585666581086541674678603195651959325668882727539665205569934576642431303699364715528043862641 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (120314132226781332442140216951375816385110722145409492043022148063837968035041762781344941124977751696376805640445447255003281394930887365847707528420536851 : Int) * 100000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P03AtanShifted.hi) = N3.frac (120314132226781332442140216951375816385110722145409492043022148063837968035041762781344941124977751696376805640445447255003281394930887365847707528420536851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (274932552334867707306523676347212667472396638802254348491447060598844653725794464087448387144426571375739246015868771717523218049187492160911 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (120314132226854036070453116899197694178594292432411540978142038985141078240999185417231311011228755340973225644786393579638105332332149231313640037336075757 : Int) * 200000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P03AtanShifted.lo) = N3.frac (120314132226854036070453116899197694178594292432411540978142038985141078240999185417231311011228755340973225644786393579638105332332149231313640037336075757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082P03AtanPositive.lo = N3.frac (120314132226781332442140216951375816385110722145409492043022148063837968035041762781344941124977751696376805640445447255003281394930887365847707528420536851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_67151b54dd71b160
  have hBridge46 : q11EdgeS001G026082P03AtanPositive.hi = N3.frac (120314132226854036070453116899197694178594292432411540978142038985141078240999185417231311011228755340973225644786393579638105332332149231313640037336075757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6df02878064a3988
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (120314132226781332442140216951375816385110722145409492043022148063837968035041762781344941124977751696376805640445447255003281394930887365847707528420536851 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (120314132226781332442140216951375816385110722145409492043022148063837968035041762781344941124977751696376805640445447255003281394930887365847707528420536851 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P03AtanShifted.hi) = q11EdgeS001G026082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (120314132226854036070453116899197694178594292432411540978142038985141078240999185417231311011228755340973225644786393579638105332332149231313640037336075757 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (120314132226854036070453116899197694178594292432411540978142038985141078240999185417231311011228755340973225644786393579638105332332149231313640037336075757 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P03AtanShifted.lo) = q11EdgeS001G026082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082P03AtanValue_exact : atanI q11EdgeS001G026082P03AtanArgument = q11EdgeS001G026082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082P03AtanArgument q11EdgeS001G026082P03AtanMagnitude q11EdgeS001G026082P03AtanPositive q11EdgeS001G026082P03AtanValue
    q11EdgeS001G026082P03AtanMagnitude_exact q11EdgeS001G026082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P03AtanArgument = N3.frac (741408257352532339613) (48709384887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48709384887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48709384887499999999 rfl
  have hInt7 : (0 : Int) * 48709384887500000000 ≤ (741408257352532339613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741408257352532339613 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P03AtanPositive.lo = N3.frac (120314132226781332442140216951375816385110722145409492043022148063837968035041762781344941124977751696376805640445447255003281394930887365847707528420536851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_67151b54dd71b160
  have hBridge10 : q11EdgeS001G026082P03AtanPositive.hi = N3.frac (120314132226854036070453116899197694178594292432411540978142038985141078240999185417231311011228755340973225644786393579638105332332149231313640037336075757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6df02878064a3988
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1654976261795 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (120314132226781332442140216951375816385110722145409492043022148063837968035041762781344941124977751696376805640445447255003281394930887365847707528420536851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20328625778234793820996675835824087832451332115640689155676364153087178441056006231851865078658271944857399672609869571231592561640230691634255310803173376 rfl
  have hInt13 : (120314132226781332442140216951375816385110722145409492043022148063837968035041762781344941124977751696376805640445447255003281394930887365847707528420536851 : Int) * 1099511627776 < ((1654976261795 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 59604114299635353602817510996000043637177025042953651726598357580535616317410813729642949080036747124196672069954241720311537639436300508365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS001G026082P03AtanPositive.lo) = N3.frac (1654976261795) 1099511627776 := root129_rdn_cert (1654976261795 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1654976261797 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (120314132226854036070453116899197694178594292432411540978142038985141078240999185417231311011228755340973225644786393579638105332332149231313640037336075757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20334370411902548685840807422067488136553294657925028870948660063228758615600292473826030303881598430886207417525554466919423335445473043114070347121426431 rfl
  have hInt17 : (120314132226854036070453116899197694178594292432411540978142038985141078240999185417231311011228755340973225644786393579638105332332149231313640037336075757 : Int) * 1099511627776 ≤ (1654976261797 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59598369665967598737973379409756643333075062500669312011326061670394036142866527487668783854813420638167864325038556824623706865631058156885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS001G026082P03AtanPositive.hi) = N3.frac (1654976261797) 1099511627776 := root129_rup_cert (1654976261797 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082P03AtanValue.lo = N3.frac (1654976261795) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G026082P03AtanValue.hi = N3.frac (1654976261797) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1654976261795 : Int) * 1099511627776 = (1654976261795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082P03AtanPositive.lo) = q11EdgeS001G026082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1654976261797 : Int) * 1099511627776 = (1654976261797 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082P03AtanPositive.hi) = q11EdgeS001G026082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082P03 : EV := ⟨⟨((-634769623045 : Rat) / 1099511627776), ((-634769623039 : Rat) / 1099511627776)⟩, ⟨((633116125645 : Rat) / 1099511627776), ((39569757853 : Rat) / 68719476736)⟩, ⟨((1654976261795 : Rat) / 1099511627776), ((1654976261797 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G026082P03AtU_exact : edge q11EdgeS001G026082P03U q11EdgeS001G026082Y = q11EdgeS001G026082P03 := by
  refine q11Edge082_exact q11EdgeS001G026082P03U q11EdgeS001G026082Y q11EdgeS001G026082P03LogArgument q11EdgeS001G026082P03AtanArgument q11EdgeS001G026082P03LogValue q11EdgeS001G026082P03AtanValue q11EdgeS001G026082P03
    q11EdgeS001G026082P03LogArgument_exact q11EdgeS001G026082P03AtanArgument_exact q11EdgeS001G026082P03LogValue_exact q11EdgeS001G026082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P03U = N3.frac (2224224772057597018839) (1253257517985555961250) := rfl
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
  have hInt17 : 0 < (1253257517985555961250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253257517985555961249 rfl
  have hInt18 : (0 : Int) * 1253257517985555961250 ≤ (2224224772057597018839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2224224772057597018839 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082P03LogValue.lo = N3.frac (633116125645) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G026082P03LogValue.hi = N3.frac (39569757853) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (633116125645 : Int) * (1099511627776 : Int) = (633116125645 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.lo) = N3.frac (633116125645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39569757853 : Int) * (68719476736 : Int) = (39569757853 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.hi) = N3.frac (39569757853) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082P03AtanValue.lo = N3.frac (1654976261795) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G026082P03AtanValue.hi = N3.frac (1654976261797) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((633116125645 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-466395502131 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.lo) - (1 : Rat)) = N3.frac (-466395502131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253257517985555961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377971213622808231410327879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2224224772057597018839 : Int) * (-466395502131 : Int) * (1377971213622808231410327879680000 : Int) = (-1037368429416011979654664071645909 : Int) * 1253257517985555961250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1037368429416011979654664071645909) (1377971213622808231410327879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (1654976261795 : Int) * (8612320085142551446314549248 : Int) = (1511491419664661561682421875 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082P03AtanValue.lo) = N3.frac (1511491419664661561682421875) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1377971213622808231410327879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1377971213622808231410327879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1037368429416011979654664071645909 : Int) * 8612320085142551446314549248 + (1511491419664661561682421875 : Int) * 1377971213622808231410327879680000) * (1377971213622808231410327879680000 : Int) = (-795529802269666129785476571645909 : Int) * 1377971213622808231410327879680000 * 8612320085142551446314549248 := rfl
  have hBridge57 : ((q11EdgeS001G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P03AtanValue.lo)) = N3.frac (-795529802269666129785476571645909) (1377971213622808231410327879680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((39569757853 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-29149718883 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.hi) - (1 : Rat)) = N3.frac (-29149718883) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253257517985555961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86123200851425514463145492480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2224224772057597018839 : Int) * (-29149718883 : Int) * (86123200851425514463145492480000 : Int) = (-64835526838083706583655705036837 : Int) * 1253257517985555961250 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS001G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.hi) - (1 : Rat))) = N3.frac (-64835526838083706583655705036837) (86123200851425514463145492480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (1654976261797 : Int) * (8612320085142551446314549248 : Int) = (1511491419666488163615703125 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082P03AtanValue.hi) = N3.frac (1511491419666488163615703125) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86123200851425514463145492480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86123200851425514463145492480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-64835526838083706583655705036837 : Int) * 8612320085142551446314549248 + (1511491419666488163615703125 : Int) * 86123200851425514463145492480000) * (86123200851425514463145492480000 : Int) = (-49720612641418824947498673786837 : Int) * 86123200851425514463145492480000 * 8612320085142551446314549248 := rfl
  have hBridge77 : ((q11EdgeS001G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P03AtanValue.hi)) = N3.frac (-49720612641418824947498673786837) (86123200851425514463145492480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1377971213622808231410327879680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-634769623045 : Int) * 1377971213622808231410327879680000 ≤ (-795529802269666129785476571645909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371124198173533930022423144431616 rfl
  have hInt80 : (-795529802269666129785476571645909 : Int) * 1099511627776 < ((-634769623045 : Int)+1) * 1377971213622808231410327879680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006847015449274301387904735248383 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P03AtanValue.lo))) = N3.frac (-634769623045) 1099511627776 := root129_rdn_cert (-634769623045 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86123200851425514463145492480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-634769623039 : Int)-1) * 86123200851425514463145492480000 < (-49720612641418824947498673786837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71205646215467679238382826815487 rfl
  have hInt84 : (-49720612641418824947498673786837 : Int) * 1099511627776 ≤ (-634769623039 : Int) * 86123200851425514463145492480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14917554635957835224762665664512 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P03AtanValue.hi))) = N3.frac (-634769623039) 1099511627776 := root129_rup_cert (-634769623039 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082P03.g.lo = N3.frac (-634769623045) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-634769623045 : Int) * 1099511627776 = (-634769623045 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P03AtanValue.lo))) = q11EdgeS001G026082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082P03.g.hi = N3.frac (-634769623039) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-634769623039 : Int) * 1099511627776 = (-634769623039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P03AtanValue.hi))) = q11EdgeS001G026082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082P03.l.lo = N3.frac (633116125645) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (633116125645 : Int) * 1099511627776 = (633116125645 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.lo) = q11EdgeS001G026082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082P03.l.hi = N3.frac (39569757853) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39569757853 : Int) * 68719476736 = (39569757853 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P03LogValue.hi) = q11EdgeS001G026082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082P03.a.lo = N3.frac (1654976261795) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1654976261795 : Int) * 1099511627776 = (1654976261795 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G026082P03AtanValue.lo = q11EdgeS001G026082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082P03.a.hi = N3.frac (1654976261797) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1654976261797 : Int) * 1099511627776 = (1654976261797 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G026082P03AtanValue.hi = q11EdgeS001G026082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082P03_exact : edge (q11EdgeS001G026082X - pinnedEdge 3) q11EdgeS001G026082Y = q11EdgeS001G026082P03 := by
  rw [q11EdgeS001G026082P03U_exact]
  exact q11EdgeS001G026082P03AtU_exact

end Li2Lean.P0.Q11Data
end
