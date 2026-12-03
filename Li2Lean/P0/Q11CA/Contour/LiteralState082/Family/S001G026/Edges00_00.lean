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
def q11EdgeS001G026082P00U : Rat := ((10776785365208722017231 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082P00LogArgument : Rat := ((116480757809137968314162702129106977860907361 : Rat) / 25130470502197057979084271764086584025000000)
def q11EdgeS001G026082P00AtanArgument : Rat := ((3592261788402907339077 : Rat) / 194837539550000000000)
theorem q11EdgeS001G026082P00U_exact : q11EdgeS001G026082X - pinnedEdge 0 = q11EdgeS001G026082P00U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 32 - (8 : Int) * 5013030071942223845000) * (5013030071942223845000 : Int) = (10776785365208722017231 : Int) * 5013030071942223845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G026082X - pinnedEdge 0) = N3.frac (10776785365208722017231) (5013030071942223845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082P00U = N3.frac (10776785365208722017231) (5013030071942223845000) := rfl
  have hInt9 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10776785365208722017231 : Int) * 5013030071942223845000 = (10776785365208722017231 : Int) * 5013030071942223845000 := rfl
  have hBridge12 : (q11EdgeS001G026082X - pinnedEdge 0) = q11EdgeS001G026082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082P00LogArgument_exact : q11EdgeS001G026082P00U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082P00LogArgument := by
  have hBridge1 : q11EdgeS001G026082P00U = N3.frac (10776785365208722017231) (5013030071942223845000) := rfl
  have hInt2 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10776785365208722017231 : Int) * (10776785365208722017231 : Int) * (25130470502197057979084271764086584025000000 : Int) = (116139102807776887986340202129106977860907361 : Int) * 5013030071942223845000 * 5013030071942223845000 := rfl
  have hBridge6 : (q11EdgeS001G026082P00U * q11EdgeS001G026082P00U) = N3.frac (116139102807776887986340202129106977860907361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00U ^ 2) = (q11EdgeS001G026082P00U * q11EdgeS001G026082P00U) := pow_two q11EdgeS001G026082P00U
  have hBridge8 : (q11EdgeS001G026082P00U ^ 2) = N3.frac (116139102807776887986340202129106977860907361) (25130470502197057979084271764086584025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt10 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116902523730000000 : Int) * (116902523730000000 : Int) * (1005218820087882319163370870563463361 : Int) = (13666200054443213112900000000000000 : Int) * 1002606014388444769 * 1002606014388444769 := rfl
  have hBridge14 : (q11EdgeS001G026082Y * q11EdgeS001G026082Y) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G026082Y ^ 2) = (q11EdgeS001G026082Y * q11EdgeS001G026082Y) := pow_two q11EdgeS001G026082Y
  have hBridge16 : (q11EdgeS001G026082Y ^ 2) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := hBridge15.trans hBridge14
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116139102807776887986340202129106977860907361 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 25130470502197057979084271764086584025000000) * (25130470502197057979084271764086584025000000 : Int) = (116480757809137968314162702129106977860907361 : Int) * 25130470502197057979084271764086584025000000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082P00U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (116480757809137968314162702129106977860907361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082P00LogArgument = N3.frac (116480757809137968314162702129106977860907361) (25130470502197057979084271764086584025000000) := rfl
  have hInt23 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116480757809137968314162702129106977860907361 : Int) * 25130470502197057979084271764086584025000000 = (116480757809137968314162702129106977860907361 : Int) * 25130470502197057979084271764086584025000000 := rfl
  have hBridge26 : ((q11EdgeS001G026082P00U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082P00AtanArgument_exact : q11EdgeS001G026082P00U / q11EdgeS001G026082Y = q11EdgeS001G026082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G026082P00U = N3.frac (10776785365208722017231) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10776785365208722017231 : Int) * 1002606014388444769 * (194837539550000000000 : Int) = (3592261788402907339077 : Int) * 5013030071942223845000 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082P00U / q11EdgeS001G026082Y) = N3.frac (3592261788402907339077) (194837539550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082P00AtanArgument = N3.frac (3592261788402907339077) (194837539550000000000) := rfl
  have hInt10 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592261788402907339077 : Int) * 194837539550000000000 = (3592261788402907339077 : Int) * 194837539550000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082P00U / q11EdgeS001G026082Y) = q11EdgeS001G026082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082P00LogK : Int := 2
def q11EdgeS001G026082P00LogDown : Rat := ((1274070332389 : Rat) / 1099511627776)
def q11EdgeS001G026082P00LogUp : Rat := ((637035166195 : Rat) / 549755813888)
def q11EdgeS001G026082P00LogY : Rat := ((174558704613 : Rat) / 2373581960165)
theorem q11EdgeS001G026082P00LogK_exact : logRed q11EdgeS001G026082P00LogArgument = q11EdgeS001G026082P00LogK := by
  have hBridge1 : q11EdgeS001G026082P00LogArgument = N3.frac (116480757809137968314162702129106977860907361) (25130470502197057979084271764086584025000000) := rfl
  have hInt2 : (25130470502197057979084271764086584025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10848294299979218449948061310573280230566241 : Int) * 116480757809137968314162702129106977860907361 + (-50282287428230130354177480557858667021364763 : Int) * 25130470502197057979084271764086584025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082P00LogArgument.num = (116480757809137968314162702129106977860907361 : Int) ∧ q11EdgeS001G026082P00LogArgument.den = (25130470502197057979084271764086584025000000 : Nat) := N3.canonical hInt2 (10848294299979218449948061310573280230566241) (-50282287428230130354177480557858667021364763) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116480757809137968314162702129106977860907361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116480757809137968314162702129106977860907361 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116480757809137968314162702129106977860907361 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25130470502197057979084271764086584025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25130470502197057979084271764086584025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25130470502197057979084271764086584025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100521882008788231916337087056346336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116480757809137968314162702129106977860907361 : Int) * 1 * (100521882008788231916337087056346336100000000 : Int) = (116480757809137968314162702129106977860907361 : Int) * 25130470502197057979084271764086584025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082P00LogArgument / pow2z (2 : Int)) = N3.frac (116480757809137968314162702129106977860907361) (100521882008788231916337087056346336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100521882008788231916337087056346336100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100521882008788231916337087056346336099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116480757809137968314162702129106977860907361 : Int) * 3 ≤ (4 : Int) * 100521882008788231916337087056346336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52645254607739022722860241838064410817277917 rfl
  have hBridge42 : (q11EdgeS001G026082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100521882008788231916337087056346336100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100521882008788231916337087056346336099999999 rfl
  have hInt45 : (2 : Int) * 100521882008788231916337087056346336100000000 ≤ (116480757809137968314162702129106977860907361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148398509409837441109813932274628261382722083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G026082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G026082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116480757809137968314162702129106977860907361 : Int) - (Nat.log2 25130470502197057979084271764086584025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G026082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G026082P00LogDown_exact : rdn (q11EdgeS001G026082P00LogArgument / pow2z q11EdgeS001G026082P00LogK) = q11EdgeS001G026082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G026082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P00LogArgument = N3.frac (116480757809137968314162702129106977860907361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100521882008788231916337087056346336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116480757809137968314162702129106977860907361 : Int) * 1 * (100521882008788231916337087056346336100000000 : Int) = (116480757809137968314162702129106977860907361 : Int) * 25130470502197057979084271764086584025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P00LogArgument / pow2z q11EdgeS001G026082P00LogK) = N3.frac (116480757809137968314162702129106977860907361) (100521882008788231916337087056346336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100521882008788231916337087056346336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1274070332389 : Int) * 100521882008788231916337087056346336100000000 ≤ (116480757809137968314162702129106977860907361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2649411711332227233828130256937066550459136 rfl
  have hInt18 : (116480757809137968314162702129106977860907361 : Int) * 1099511627776 < ((1274070332389 : Int)+1) * 100521882008788231916337087056346336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97872470297456004682508956799409269549540863 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082P00LogArgument / pow2z q11EdgeS001G026082P00LogK)) = N3.frac (1274070332389) 1099511627776 := root129_rdn_cert (1274070332389 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P00LogDown = N3.frac (1274070332389) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274070332389 : Int) * 1099511627776 = (1274070332389 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082P00LogArgument / pow2z q11EdgeS001G026082P00LogK)) = q11EdgeS001G026082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P00LogUp_exact : rup (q11EdgeS001G026082P00LogArgument / pow2z q11EdgeS001G026082P00LogK) = q11EdgeS001G026082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G026082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P00LogArgument = N3.frac (116480757809137968314162702129106977860907361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100521882008788231916337087056346336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116480757809137968314162702129106977860907361 : Int) * 1 * (100521882008788231916337087056346336100000000 : Int) = (116480757809137968314162702129106977860907361 : Int) * 25130470502197057979084271764086584025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P00LogArgument / pow2z q11EdgeS001G026082P00LogK) = N3.frac (116480757809137968314162702129106977860907361) (100521882008788231916337087056346336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100521882008788231916337087056346336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1274070332390 : Int)-1) * 100521882008788231916337087056346336100000000 < (116480757809137968314162702129106977860907361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2649411711332227233828130256937066550459135 rfl
  have hInt18 : (116480757809137968314162702129106977860907361 : Int) * 1099511627776 ≤ (1274070332390 : Int) * 100521882008788231916337087056346336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97872470297456004682508956799409269549540864 rfl
  have hBridge19 : (rup (q11EdgeS001G026082P00LogArgument / pow2z q11EdgeS001G026082P00LogK)) = N3.frac (1274070332390) 1099511627776 := root129_rup_cert (1274070332390 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P00LogUp = N3.frac (637035166195) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274070332390 : Int) * 549755813888 = (637035166195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082P00LogArgument / pow2z q11EdgeS001G026082P00LogK)) = q11EdgeS001G026082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P00LogY_exact : logCoordinate q11EdgeS001G026082P00LogDown = q11EdgeS001G026082P00LogY := by
  have hBridge1 : q11EdgeS001G026082P00LogDown = N3.frac (1274070332389) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1274070332389 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (174558704613 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082P00LogDown - (1 : Rat)) = N3.frac (174558704613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1274070332389 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2373581960165 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082P00LogDown + (1 : Rat)) = N3.frac (2373581960165) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174558704613 : Int) * 1099511627776 * (2373581960165 : Int) = (174558704613 : Int) * 1099511627776 * (2373581960165 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082P00LogDown - (1 : Rat)) / (q11EdgeS001G026082P00LogDown + (1 : Rat))) = N3.frac (174558704613) (2373581960165) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082P00LogDown = ((q11EdgeS001G026082P00LogDown - (1 : Rat)) / (q11EdgeS001G026082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082P00LogDown = N3.frac (174558704613) (2373581960165) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt23 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174558704613 : Int) * 2373581960165 = (174558704613 : Int) * 2373581960165 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082P00LogDown = q11EdgeS001G026082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082P00LogH0 : Rat := ((437842433019194391297615718260504381707451268373166993674482436973077492998515023425733388676569922615067413917265967712007868 : Rat) / 437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125)
def q11EdgeS001G026082P00LogH1 : Rat := ((77828215972767003841478830742157744282349771409393989235964231841600795368891911255510004614593227341 : Rat) / 232726501234901282746360598819415072128886808994838218113513015221229342492605582984183531736590234375)
def q11EdgeS001G026082P00LogH2 : Rat := ((2764570753074051658217513308268963203901858905642038593174207764649219358688 : Rat) / 13769435010918405857677670557680359094735660208521682848683217019264150203125)
def q11EdgeS001G026082P00LogH3 : Rat := ((350623267267753443924515246679765774210003336054727 : Rat) / 2444036319635164421442971239679438345566293092448125)
def q11EdgeS001G026082P00LogH4 : Rat := ((62247041210033477402417396 : Rat) / 557755240840451641035895275)
def q11EdgeS001G026082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P00LogP1 : Rat := ((30470741356168587479769 : Rat) / 5633891321620723646827225)
def q11EdgeS001G026082P00LogP2 : Rat := ((928466078794522689719830584991862862984293361 : Rat) / 31740731423833304174584042073758939552809001200625)
def q11EdgeS001G026082P00LogP3 : Rat := ((28291049744923944904201372213286382065641492408901924491962348513609 : Rat) / 178823831310628647502307409840004663567995587123658218814067753496937015625)
def q11EdgeS001G026082P00LogP4 : Rat := ((862049259472076815843630348623315334160268386102982472696719142719304753146951784508676321 : Rat) / 1007474031319918972927967960257208104454055450194104840318238161130862954513444082182612691500390625)
def q11EdgeS001G026082P00LogP5 : Rat := ((26267280021650316471826433474784604188492297035386975426888807665940305374628060699283430988167506192871556849849 : Rat) / 5675999201811536630806738652318201207416940052402554137970675037981571312879449691520827654005399978854773087900629384765625)
def q11EdgeS001G026082P00LogP6 : Rat := ((800383495669761208027806345944288508350292728393862225392922186556963812606942565610440710325767727021032056829472922457683451658204881 : Rat) / 31977962644612170625912541383666213439853203976901404221441845348077967275014008220749162310928900025403664653995400654401121131685678748281494140625)
theorem q11EdgeS001G026082P00LogH6_exact : hsum (q11EdgeS001G026082P00LogY ^ 2) 6 0 = q11EdgeS001G026082P00LogH6 := by
  have hBridge1 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt2 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge6 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge8 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082P00LogH5_exact : hsum (q11EdgeS001G026082P00LogY ^ 2) 5 1 = q11EdgeS001G026082P00LogH5 := by
  have hBridge1 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt2 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge6 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge8 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30470741356168587479769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5633891321620723646827225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH6)) = q11EdgeS001G026082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P00LogY ^ 2) 5 0 q11EdgeS001G026082P00LogH6 q11EdgeS001G026082P00LogH5 q11EdgeS001G026082P00LogH6_exact hBridge32
theorem q11EdgeS001G026082P00LogH4_exact : hsum (q11EdgeS001G026082P00LogY ^ 2) 4 2 = q11EdgeS001G026082P00LogH4 := by
  have hBridge1 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt2 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge6 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge8 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P00LogH4 = N3.frac (62247041210033477402417396) (557755240840451641035895275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61972804537827960115099475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30470741356168587479769 : Int) * (1 : Int) * (61972804537827960115099475 : Int) = (30470741356168587479769 : Int) * 5633891321620723646827225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH5) = N3.frac (30470741356168587479769) (61972804537827960115099475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61972804537827960115099475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (557755240840451641035895275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61972804537827960115099475 + (30470741356168587479769 : Int) * 9) * (557755240840451641035895275 : Int) = (62247041210033477402417396 : Int) * 9 * 61972804537827960115099475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH5)) = N3.frac (62247041210033477402417396) (557755240840451641035895275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557755240840451641035895275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557755240840451641035895275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62247041210033477402417396 : Int) * 557755240840451641035895275 = (62247041210033477402417396 : Int) * 557755240840451641035895275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH5)) = q11EdgeS001G026082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P00LogY ^ 2) 4 1 q11EdgeS001G026082P00LogH5 q11EdgeS001G026082P00LogH4 q11EdgeS001G026082P00LogH5_exact hBridge32
theorem q11EdgeS001G026082P00LogH3_exact : hsum (q11EdgeS001G026082P00LogY ^ 2) 3 3 = q11EdgeS001G026082P00LogH3 := by
  have hBridge1 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt2 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge6 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge8 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P00LogH3 = N3.frac (350623267267753443924515246679765774210003336054727) (2444036319635164421442971239679438345566293092448125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P00LogH4 = N3.frac (62247041210033477402417396) (557755240840451641035895275) := rfl
  have hInt19 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557755240840451641035895275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (349148045662166345920424462811348335080899013206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30470741356168587479769 : Int) * (62247041210033477402417396 : Int) * (349148045662166345920424462811348335080899013206875 : Int) = (210745943655299714870111981202491304157760406836 : Int) * 5633891321620723646827225 * 557755240840451641035895275 := rfl
  have hBridge23 : ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH4) = N3.frac (210745943655299714870111981202491304157760406836) (349148045662166345920424462811348335080899013206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (349148045662166345920424462811348335080899013206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2444036319635164421442971239679438345566293092448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 349148045662166345920424462811348335080899013206875 + (210745943655299714870111981202491304157760406836 : Int) * 7) * (2444036319635164421442971239679438345566293092448125 : Int) = (350623267267753443924515246679765774210003336054727 : Int) * 7 * 349148045662166345920424462811348335080899013206875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH4)) = N3.frac (350623267267753443924515246679765774210003336054727) (2444036319635164421442971239679438345566293092448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2444036319635164421442971239679438345566293092448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2444036319635164421442971239679438345566293092448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350623267267753443924515246679765774210003336054727 : Int) * 2444036319635164421442971239679438345566293092448125 = (350623267267753443924515246679765774210003336054727 : Int) * 2444036319635164421442971239679438345566293092448125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH4)) = q11EdgeS001G026082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P00LogY ^ 2) 3 2 q11EdgeS001G026082P00LogH4 q11EdgeS001G026082P00LogH3 q11EdgeS001G026082P00LogH4_exact hBridge32
theorem q11EdgeS001G026082P00LogH2_exact : hsum (q11EdgeS001G026082P00LogY ^ 2) 2 4 = q11EdgeS001G026082P00LogH2 := by
  have hBridge1 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt2 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge6 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge8 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P00LogH2 = N3.frac (2764570753074051658217513308268963203901858905642038593174207764649219358688) (13769435010918405857677670557680359094735660208521682848683217019264150203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P00LogH3 = N3.frac (350623267267753443924515246679765774210003336054727) (2444036319635164421442971239679438345566293092448125) := rfl
  have hInt19 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2444036319635164421442971239679438345566293092448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13769435010918405857677670557680359094735660208521682848683217019264150203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30470741356168587479769 : Int) * (350623267267753443924515246679765774210003336054727 : Int) * (13769435010918405857677670557680359094735660208521682848683217019264150203125 : Int) = (10683750890370486681979196732891384954726863937702023437564360796389318063 : Int) * 5633891321620723646827225 * 2444036319635164421442971239679438345566293092448125 := rfl
  have hBridge23 : ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH3) = N3.frac (10683750890370486681979196732891384954726863937702023437564360796389318063) (13769435010918405857677670557680359094735660208521682848683217019264150203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13769435010918405857677670557680359094735660208521682848683217019264150203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13769435010918405857677670557680359094735660208521682848683217019264150203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13769435010918405857677670557680359094735660208521682848683217019264150203125 + (10683750890370486681979196732891384954726863937702023437564360796389318063 : Int) * 5) * (13769435010918405857677670557680359094735660208521682848683217019264150203125 : Int) = (2764570753074051658217513308268963203901858905642038593174207764649219358688 : Int) * 5 * 13769435010918405857677670557680359094735660208521682848683217019264150203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH3)) = N3.frac (2764570753074051658217513308268963203901858905642038593174207764649219358688) (13769435010918405857677670557680359094735660208521682848683217019264150203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13769435010918405857677670557680359094735660208521682848683217019264150203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13769435010918405857677670557680359094735660208521682848683217019264150203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2764570753074051658217513308268963203901858905642038593174207764649219358688 : Int) * 13769435010918405857677670557680359094735660208521682848683217019264150203125 = (2764570753074051658217513308268963203901858905642038593174207764649219358688 : Int) * 13769435010918405857677670557680359094735660208521682848683217019264150203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH3)) = q11EdgeS001G026082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P00LogY ^ 2) 2 3 q11EdgeS001G026082P00LogH3 q11EdgeS001G026082P00LogH2 q11EdgeS001G026082P00LogH3_exact hBridge32
theorem q11EdgeS001G026082P00LogH1_exact : hsum (q11EdgeS001G026082P00LogY ^ 2) 1 5 = q11EdgeS001G026082P00LogH1 := by
  have hBridge1 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt2 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge6 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge8 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P00LogH1 = N3.frac (77828215972767003841478830742157744282349771409393989235964231841600795368891911255510004614593227341) (232726501234901282746360598819415072128886808994838218113513015221229342492605582984183531736590234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P00LogH2 = N3.frac (2764570753074051658217513308268963203901858905642038593174207764649219358688) (13769435010918405857677670557680359094735660208521682848683217019264150203125) := rfl
  have hInt19 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13769435010918405857677670557680359094735660208521682848683217019264150203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77575500411633760915453532939805024042962269664946072704504338407076447497535194328061177245530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30470741356168587479769 : Int) * (2764570753074051658217513308268963203901858905642038593174207764649219358688 : Int) * (77575500411633760915453532939805024042962269664946072704504338407076447497535194328061177245530078125 : Int) = (84238520377747642008432600784240079795833914815972177153297811508115957118905642482942456354383072 : Int) * 5633891321620723646827225 * 13769435010918405857677670557680359094735660208521682848683217019264150203125 := rfl
  have hBridge23 : ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH2) = N3.frac (84238520377747642008432600784240079795833914815972177153297811508115957118905642482942456354383072) (77575500411633760915453532939805024042962269664946072704504338407076447497535194328061177245530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77575500411633760915453532939805024042962269664946072704504338407076447497535194328061177245530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232726501234901282746360598819415072128886808994838218113513015221229342492605582984183531736590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77575500411633760915453532939805024042962269664946072704504338407076447497535194328061177245530078125 + (84238520377747642008432600784240079795833914815972177153297811508115957118905642482942456354383072 : Int) * 3) * (232726501234901282746360598819415072128886808994838218113513015221229342492605582984183531736590234375 : Int) = (77828215972767003841478830742157744282349771409393989235964231841600795368891911255510004614593227341 : Int) * 3 * 77575500411633760915453532939805024042962269664946072704504338407076447497535194328061177245530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH2)) = N3.frac (77828215972767003841478830742157744282349771409393989235964231841600795368891911255510004614593227341) (232726501234901282746360598819415072128886808994838218113513015221229342492605582984183531736590234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232726501234901282746360598819415072128886808994838218113513015221229342492605582984183531736590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232726501234901282746360598819415072128886808994838218113513015221229342492605582984183531736590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77828215972767003841478830742157744282349771409393989235964231841600795368891911255510004614593227341 : Int) * 232726501234901282746360598819415072128886808994838218113513015221229342492605582984183531736590234375 = (77828215972767003841478830742157744282349771409393989235964231841600795368891911255510004614593227341 : Int) * 232726501234901282746360598819415072128886808994838218113513015221229342492605582984183531736590234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH2)) = q11EdgeS001G026082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P00LogY ^ 2) 1 4 q11EdgeS001G026082P00LogH2 q11EdgeS001G026082P00LogH1 q11EdgeS001G026082P00LogH2_exact hBridge32
theorem q11EdgeS001G026082P00LogH0_exact : hsum (q11EdgeS001G026082P00LogY ^ 2) 0 6 = q11EdgeS001G026082P00LogH0 := by
  have hBridge1 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt2 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge6 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge8 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P00LogH0 = N3.frac (437842433019194391297615718260504381707451268373166993674482436973077492998515023425733388676569922615067413917265967712007868) (437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P00LogH1 = N3.frac (77828215972767003841478830742157744282349771409393989235964231841600795368891911255510004614593227341) (232726501234901282746360598819415072128886808994838218113513015221229342492605582984183531736590234375) := rfl
  have hInt19 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232726501234901282746360598819415072128886808994838218113513015221229342492605582984183531736590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30470741356168587479769 : Int) * (77828215972767003841478830742157744282349771409393989235964231841600795368891911255510004614593227341 : Int) * (437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 : Int) = (790494479706070725496842032002888736346884338170325050740459048496501906797397178629659318154124243249886148917505085054743 : Int) * 5633891321620723646827225 * 232726501234901282746360598819415072128886808994838218113513015221229342492605582984183531736590234375 := rfl
  have hBridge23 : ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH1) = N3.frac (790494479706070725496842032002888736346884338170325050740459048496501906797397178629659318154124243249886148917505085054743) (437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 + (790494479706070725496842032002888736346884338170325050740459048496501906797397178629659318154124243249886148917505085054743 : Int) * 1) * (437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 : Int) = (437842433019194391297615718260504381707451268373166993674482436973077492998515023425733388676569922615067413917265967712007868 : Int) * 1 * 437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH1)) = N3.frac (437842433019194391297615718260504381707451268373166993674482436973077492998515023425733388676569922615067413917265967712007868) (437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (437842433019194391297615718260504381707451268373166993674482436973077492998515023425733388676569922615067413917265967712007868 : Int) * 437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 = (437842433019194391297615718260504381707451268373166993674482436973077492998515023425733388676569922615067413917265967712007868 : Int) * 437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P00LogY ^ 2) * q11EdgeS001G026082P00LogH1)) = q11EdgeS001G026082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P00LogY ^ 2) 0 5 q11EdgeS001G026082P00LogH1 q11EdgeS001G026082P00LogH0 q11EdgeS001G026082P00LogH1_exact hBridge32
theorem q11EdgeS001G026082P00LogP0_exact : (q11EdgeS001G026082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P00LogP0 := by
  have hBridge1 : q11EdgeS001G026082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082P00LogP1_exact : (q11EdgeS001G026082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P00LogP1 := by
  have hBridge1 : q11EdgeS001G026082P00LogP1 = N3.frac (30470741356168587479769) (5633891321620723646827225) := rfl
  have hBridge2 : q11EdgeS001G026082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt4 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge8 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge10 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30470741356168587479769 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 1 * 5633891321620723646827225 := rfl
  have hBridge15 : (q11EdgeS001G026082P00LogP0 * (q11EdgeS001G026082P00LogY ^ 2)) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30470741356168587479769 : Int) * 5633891321620723646827225 = (30470741356168587479769 : Int) * 5633891321620723646827225 := rfl
  have hBridge19 : (q11EdgeS001G026082P00LogP0 * (q11EdgeS001G026082P00LogY ^ 2)) = q11EdgeS001G026082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P00LogY ^ 2) 0 q11EdgeS001G026082P00LogP0 q11EdgeS001G026082P00LogP1 q11EdgeS001G026082P00LogP0_exact hBridge19
theorem q11EdgeS001G026082P00LogP2_exact : (q11EdgeS001G026082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P00LogP2 := by
  have hBridge1 : q11EdgeS001G026082P00LogP2 = N3.frac (928466078794522689719830584991862862984293361) (31740731423833304174584042073758939552809001200625) := rfl
  have hBridge2 : q11EdgeS001G026082P00LogP1 = N3.frac (30470741356168587479769) (5633891321620723646827225) := rfl
  have hBridge3 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt4 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge8 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge10 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge9.trans hBridge8
  have hInt11 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31740731423833304174584042073758939552809001200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30470741356168587479769 : Int) * (30470741356168587479769 : Int) * (31740731423833304174584042073758939552809001200625 : Int) = (928466078794522689719830584991862862984293361 : Int) * 5633891321620723646827225 * 5633891321620723646827225 := rfl
  have hBridge15 : (q11EdgeS001G026082P00LogP1 * (q11EdgeS001G026082P00LogY ^ 2)) = N3.frac (928466078794522689719830584991862862984293361) (31740731423833304174584042073758939552809001200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31740731423833304174584042073758939552809001200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31740731423833304174584042073758939552809001200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (928466078794522689719830584991862862984293361 : Int) * 31740731423833304174584042073758939552809001200625 = (928466078794522689719830584991862862984293361 : Int) * 31740731423833304174584042073758939552809001200625 := rfl
  have hBridge19 : (q11EdgeS001G026082P00LogP1 * (q11EdgeS001G026082P00LogY ^ 2)) = q11EdgeS001G026082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P00LogY ^ 2) 1 q11EdgeS001G026082P00LogP1 q11EdgeS001G026082P00LogP2 q11EdgeS001G026082P00LogP1_exact hBridge19
theorem q11EdgeS001G026082P00LogP3_exact : (q11EdgeS001G026082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P00LogP3 := by
  have hBridge1 : q11EdgeS001G026082P00LogP3 = N3.frac (28291049744923944904201372213286382065641492408901924491962348513609) (178823831310628647502307409840004663567995587123658218814067753496937015625) := rfl
  have hBridge2 : q11EdgeS001G026082P00LogP2 = N3.frac (928466078794522689719830584991862862984293361) (31740731423833304174584042073758939552809001200625) := rfl
  have hBridge3 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt4 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge8 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge10 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge9.trans hBridge8
  have hInt11 : (31740731423833304174584042073758939552809001200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178823831310628647502307409840004663567995587123658218814067753496937015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (928466078794522689719830584991862862984293361 : Int) * (30470741356168587479769 : Int) * (178823831310628647502307409840004663567995587123658218814067753496937015625 : Int) = (28291049744923944904201372213286382065641492408901924491962348513609 : Int) * 31740731423833304174584042073758939552809001200625 * 5633891321620723646827225 := rfl
  have hBridge15 : (q11EdgeS001G026082P00LogP2 * (q11EdgeS001G026082P00LogY ^ 2)) = N3.frac (28291049744923944904201372213286382065641492408901924491962348513609) (178823831310628647502307409840004663567995587123658218814067753496937015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178823831310628647502307409840004663567995587123658218814067753496937015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178823831310628647502307409840004663567995587123658218814067753496937015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28291049744923944904201372213286382065641492408901924491962348513609 : Int) * 178823831310628647502307409840004663567995587123658218814067753496937015625 = (28291049744923944904201372213286382065641492408901924491962348513609 : Int) * 178823831310628647502307409840004663567995587123658218814067753496937015625 := rfl
  have hBridge19 : (q11EdgeS001G026082P00LogP2 * (q11EdgeS001G026082P00LogY ^ 2)) = q11EdgeS001G026082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P00LogY ^ 2) 2 q11EdgeS001G026082P00LogP2 q11EdgeS001G026082P00LogP3 q11EdgeS001G026082P00LogP2_exact hBridge19
theorem q11EdgeS001G026082P00LogP4_exact : (q11EdgeS001G026082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P00LogP4 := by
  have hBridge1 : q11EdgeS001G026082P00LogP4 = N3.frac (862049259472076815843630348623315334160268386102982472696719142719304753146951784508676321) (1007474031319918972927967960257208104454055450194104840318238161130862954513444082182612691500390625) := rfl
  have hBridge2 : q11EdgeS001G026082P00LogP3 = N3.frac (28291049744923944904201372213286382065641492408901924491962348513609) (178823831310628647502307409840004663567995587123658218814067753496937015625) := rfl
  have hBridge3 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt4 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge8 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge10 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge9.trans hBridge8
  have hInt11 : (178823831310628647502307409840004663567995587123658218814067753496937015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1007474031319918972927967960257208104454055450194104840318238161130862954513444082182612691500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28291049744923944904201372213286382065641492408901924491962348513609 : Int) * (30470741356168587479769 : Int) * (1007474031319918972927967960257208104454055450194104840318238161130862954513444082182612691500390625 : Int) = (862049259472076815843630348623315334160268386102982472696719142719304753146951784508676321 : Int) * 178823831310628647502307409840004663567995587123658218814067753496937015625 * 5633891321620723646827225 := rfl
  have hBridge15 : (q11EdgeS001G026082P00LogP3 * (q11EdgeS001G026082P00LogY ^ 2)) = N3.frac (862049259472076815843630348623315334160268386102982472696719142719304753146951784508676321) (1007474031319918972927967960257208104454055450194104840318238161130862954513444082182612691500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1007474031319918972927967960257208104454055450194104840318238161130862954513444082182612691500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1007474031319918972927967960257208104454055450194104840318238161130862954513444082182612691500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (862049259472076815843630348623315334160268386102982472696719142719304753146951784508676321 : Int) * 1007474031319918972927967960257208104454055450194104840318238161130862954513444082182612691500390625 = (862049259472076815843630348623315334160268386102982472696719142719304753146951784508676321 : Int) * 1007474031319918972927967960257208104454055450194104840318238161130862954513444082182612691500390625 := rfl
  have hBridge19 : (q11EdgeS001G026082P00LogP3 * (q11EdgeS001G026082P00LogY ^ 2)) = q11EdgeS001G026082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P00LogY ^ 2) 3 q11EdgeS001G026082P00LogP3 q11EdgeS001G026082P00LogP4 q11EdgeS001G026082P00LogP3_exact hBridge19
theorem q11EdgeS001G026082P00LogP5_exact : (q11EdgeS001G026082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P00LogP5 := by
  have hBridge1 : q11EdgeS001G026082P00LogP5 = N3.frac (26267280021650316471826433474784604188492297035386975426888807665940305374628060699283430988167506192871556849849) (5675999201811536630806738652318201207416940052402554137970675037981571312879449691520827654005399978854773087900629384765625) := rfl
  have hBridge2 : q11EdgeS001G026082P00LogP4 = N3.frac (862049259472076815843630348623315334160268386102982472696719142719304753146951784508676321) (1007474031319918972927967960257208104454055450194104840318238161130862954513444082182612691500390625) := rfl
  have hBridge3 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt4 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge8 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge10 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge9.trans hBridge8
  have hInt11 : (1007474031319918972927967960257208104454055450194104840318238161130862954513444082182612691500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5675999201811536630806738652318201207416940052402554137970675037981571312879449691520827654005399978854773087900629384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (862049259472076815843630348623315334160268386102982472696719142719304753146951784508676321 : Int) * (30470741356168587479769 : Int) * (5675999201811536630806738652318201207416940052402554137970675037981571312879449691520827654005399978854773087900629384765625 : Int) = (26267280021650316471826433474784604188492297035386975426888807665940305374628060699283430988167506192871556849849 : Int) * 1007474031319918972927967960257208104454055450194104840318238161130862954513444082182612691500390625 * 5633891321620723646827225 := rfl
  have hBridge15 : (q11EdgeS001G026082P00LogP4 * (q11EdgeS001G026082P00LogY ^ 2)) = N3.frac (26267280021650316471826433474784604188492297035386975426888807665940305374628060699283430988167506192871556849849) (5675999201811536630806738652318201207416940052402554137970675037981571312879449691520827654005399978854773087900629384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5675999201811536630806738652318201207416940052402554137970675037981571312879449691520827654005399978854773087900629384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5675999201811536630806738652318201207416940052402554137970675037981571312879449691520827654005399978854773087900629384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26267280021650316471826433474784604188492297035386975426888807665940305374628060699283430988167506192871556849849 : Int) * 5675999201811536630806738652318201207416940052402554137970675037981571312879449691520827654005399978854773087900629384765625 = (26267280021650316471826433474784604188492297035386975426888807665940305374628060699283430988167506192871556849849 : Int) * 5675999201811536630806738652318201207416940052402554137970675037981571312879449691520827654005399978854773087900629384765625 := rfl
  have hBridge19 : (q11EdgeS001G026082P00LogP4 * (q11EdgeS001G026082P00LogY ^ 2)) = q11EdgeS001G026082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P00LogY ^ 2) 4 q11EdgeS001G026082P00LogP4 q11EdgeS001G026082P00LogP5 q11EdgeS001G026082P00LogP4_exact hBridge19
theorem q11EdgeS001G026082P00LogP6_exact : (q11EdgeS001G026082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P00LogP6 := by
  have hBridge1 : q11EdgeS001G026082P00LogP6 = N3.frac (800383495669761208027806345944288508350292728393862225392922186556963812606942565610440710325767727021032056829472922457683451658204881) (31977962644612170625912541383666213439853203976901404221441845348077967275014008220749162310928900025403664653995400654401121131685678748281494140625) := rfl
  have hBridge2 : q11EdgeS001G026082P00LogP5 = N3.frac (26267280021650316471826433474784604188492297035386975426888807665940305374628060699283430988167506192871556849849) (5675999201811536630806738652318201207416940052402554137970675037981571312879449691520827654005399978854773087900629384765625) := rfl
  have hBridge3 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hInt4 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge8 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge10 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge9.trans hBridge8
  have hInt11 : (5675999201811536630806738652318201207416940052402554137970675037981571312879449691520827654005399978854773087900629384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31977962644612170625912541383666213439853203976901404221441845348077967275014008220749162310928900025403664653995400654401121131685678748281494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26267280021650316471826433474784604188492297035386975426888807665940305374628060699283430988167506192871556849849 : Int) * (30470741356168587479769 : Int) * (31977962644612170625912541383666213439853203976901404221441845348077967275014008220749162310928900025403664653995400654401121131685678748281494140625 : Int) = (800383495669761208027806345944288508350292728393862225392922186556963812606942565610440710325767727021032056829472922457683451658204881 : Int) * 5675999201811536630806738652318201207416940052402554137970675037981571312879449691520827654005399978854773087900629384765625 * 5633891321620723646827225 := rfl
  have hBridge15 : (q11EdgeS001G026082P00LogP5 * (q11EdgeS001G026082P00LogY ^ 2)) = N3.frac (800383495669761208027806345944288508350292728393862225392922186556963812606942565610440710325767727021032056829472922457683451658204881) (31977962644612170625912541383666213439853203976901404221441845348077967275014008220749162310928900025403664653995400654401121131685678748281494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31977962644612170625912541383666213439853203976901404221441845348077967275014008220749162310928900025403664653995400654401121131685678748281494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31977962644612170625912541383666213439853203976901404221441845348077967275014008220749162310928900025403664653995400654401121131685678748281494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (800383495669761208027806345944288508350292728393862225392922186556963812606942565610440710325767727021032056829472922457683451658204881 : Int) * 31977962644612170625912541383666213439853203976901404221441845348077967275014008220749162310928900025403664653995400654401121131685678748281494140625 = (800383495669761208027806345944288508350292728393862225392922186556963812606942565610440710325767727021032056829472922457683451658204881 : Int) * 31977962644612170625912541383666213439853203976901404221441845348077967275014008220749162310928900025403664653995400654401121131685678748281494140625 := rfl
  have hBridge19 : (q11EdgeS001G026082P00LogP5 * (q11EdgeS001G026082P00LogY ^ 2)) = q11EdgeS001G026082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P00LogY ^ 2) 5 q11EdgeS001G026082P00LogP5 q11EdgeS001G026082P00LogP6 q11EdgeS001G026082P00LogP5_exact hBridge19
def q11EdgeS001G026082P00LogPositive : QI := ⟨((1686260528229 : Rat) / 1099511627776), ((1686260528231 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082P00LogPositive_exact : logPos q11EdgeS001G026082P00LogArgument q11EdgeS001G026082P00LogK = q11EdgeS001G026082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082P00LogArgument q11EdgeS001G026082P00LogK q11EdgeS001G026082P00LogDown q11EdgeS001G026082P00LogUp q11EdgeS001G026082P00LogY q11EdgeS001G026082P00LogH0 q11EdgeS001G026082P00LogP6 q11EdgeS001G026082P00LogPositive
    q11EdgeS001G026082P00LogDown_exact q11EdgeS001G026082P00LogUp_exact q11EdgeS001G026082P00LogY_exact q11EdgeS001G026082P00LogH0_exact q11EdgeS001G026082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P00LogDown = N3.frac (1274070332389) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082P00LogUp = N3.frac (637035166195) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G026082P00LogY = N3.frac (174558704613) (2373581960165) := rfl
  have hBridge7 : q11EdgeS001G026082P00LogH0 = N3.frac (437842433019194391297615718260504381707451268373166993674482436973077492998515023425733388676569922615067413917265967712007868) (437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125) := rfl
  have hBridge8 : q11EdgeS001G026082P00LogP6 = N3.frac (800383495669761208027806345944288508350292728393862225392922186556963812606942565610440710325767727021032056829472922457683451658204881) (31977962644612170625912541383666213439853203976901404221441845348077967275014008220749162310928900025403664653995400654401121131685678748281494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1274070332389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274070332388 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2373581960165 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2373581960164 rfl
  have hInt15 : (0 : Int) * 2373581960165 ≤ (174558704613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174558704613 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G026082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174558704613 : Int) * (437842433019194391297615718260504381707451268373166993674482436973077492998515023425733388676569922615067413917265967712007868 : Int) * (1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625 : Int) = (76429207932434791509746839935021214550863186537043846304145219191239823933886359621815369936884888115803821209065835278397976883343895084 : Int) * 2373581960165 * 437051938539488320572118876228501492971104384034996668623741977924580991091717626247103729358415798371817527768348462626953125 := rfl
  have hBridge21 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogH0) = N3.frac (76429207932434791509746839935021214550863186537043846304145219191239823933886359621815369936884888115803821209065835278397976883343895084) (1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (76429207932434791509746839935021214550863186537043846304145219191239823933886359621815369936884888115803821209065835278397976883343895084 : Int) * (1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625 : Int) = (152858415864869583019493679870042429101726373074087692608290438382479647867772719243630739873769776231607642418131670556795953766687790168 : Int) * 1 * 1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogH0)) = N3.frac (152858415864869583019493679870042429101726373074087692608290438382479647867772719243630739873769776231607642418131670556795953766687790168) (1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31977962644612170625912541383666213439853203976901404221441845348077967275014008220749162310928900025403664653995400654401121131685678748281494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (75902315256081703230468924919299132210650035225349208414870941003845688279876473260439220702756359724244948644804729584167936829920096454004472487499649658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174558704613 : Int) * (800383495669761208027806345944288508350292728393862225392922186556963812606942565610440710325767727021032056829472922457683451658204881 : Int) * (75902315256081703230468924919299132210650035225349208414870941003845688279876473260439220702756359724244948644804729584167936829920096454004472487499649658203125 : Int) = (139713906197738211308371892232055948283569132307786034124581931824091125662985572783449291982505587663512753246499793183772619630262850860313816053 : Int) * 2373581960165 * 31977962644612170625912541383666213439853203976901404221441845348077967275014008220749162310928900025403664653995400654401121131685678748281494140625 := rfl
  have hBridge31 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogP6) = N3.frac (139713906197738211308371892232055948283569132307786034124581931824091125662985572783449291982505587663512753246499793183772619630262850860313816053) (75902315256081703230468924919299132210650035225349208414870941003845688279876473260439220702756359724244948644804729584167936829920096454004472487499649658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2373581960165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (174558704613 : Int) * (174558704613 : Int) * (5633891321620723646827225 : Int) = (30470741356168587479769 : Int) * 2373581960165 * 2373581960165 := rfl
  have hBridge36 : (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) = N3.frac (30470741356168587479769) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G026082P00LogY ^ 2) = (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogY) := pow_two q11EdgeS001G026082P00LogY
  have hBridge38 : (q11EdgeS001G026082P00LogY ^ 2) = N3.frac (30470741356168587479769) (5633891321620723646827225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5633891321620723646827225 - (30470741356168587479769 : Int) * 1) * (5633891321620723646827225 : Int) = (5603420580264555059347456 : Int) * 1 * 5633891321620723646827225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G026082P00LogY ^ 2)) = N3.frac (5603420580264555059347456) (5633891321620723646827225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (75902315256081703230468924919299132210650035225349208414870941003845688279876473260439220702756359724244948644804729584167936829920096454004472487499649658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5633891321620723646827225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75491799737682050739991460466754251424342814170183823731813163533157634909183394568234314257778881318382152829900692337526747549320294877951533934182400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5603420580264555059347456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (139713906197738211308371892232055948283569132307786034124581931824091125662985572783449291982505587663512753246499793183772619630262850860313816053 : Int) * 5633891321620723646827225 * (75491799737682050739991460466754251424342814170183823731813163533157634909183394568234314257778881318382152829900692337526747549320294877951533934182400000000000 : Int) = (139713906197738211308371892232055948283569132307786034124581931824091125662985572783449291982505587663512753246499793183772619630262850860313816053 : Int) * 75902315256081703230468924919299132210650035225349208414870941003845688279876473260439220702756359724244948644804729584167936829920096454004472487499649658203125 * (5603420580264555059347456 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogP6) / ((1 : Rat) - (q11EdgeS001G026082P00LogY ^ 2))) = N3.frac (139713906197738211308371892232055948283569132307786034124581931824091125662985572783449291982505587663512753246499793183772619630262850860313816053) (75491799737682050739991460466754251424342814170183823731813163533157634909183394568234314257778881318382152829900692337526747549320294877951533934182400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75491799737682050739991460466754251424342814170183823731813163533157634909183394568234314257778881318382152829900692337526747549320294877951533934182400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37745899868841025369995730233377125712171407085091911865906581766578817454591697284117157128889440659191076414950346168763373774660147438975766967091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (139713906197738211308371892232055948283569132307786034124581931824091125662985572783449291982505587663512753246499793183772619630262850860313816053 : Int) * (37745899868841025369995730233377125712171407085091911865906581766578817454591697284117157128889440659191076414950346168763373774660147438975766967091200000000000 : Int) = (139713906197738211308371892232055948283569132307786034124581931824091125662985572783449291982505587663512753246499793183772619630262850860313816053 : Int) * 1 * 75491799737682050739991460466754251424342814170183823731813163533157634909183394568234314257778881318382152829900692337526747549320294877951533934182400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogP6) / ((1 : Rat) - (q11EdgeS001G026082P00LogY ^ 2)))) = N3.frac (139713906197738211308371892232055948283569132307786034124581931824091125662985572783449291982505587663512753246499793183772619630262850860313816053) (37745899868841025369995730233377125712171407085091911865906581766578817454591697284117157128889440659191076414950346168763373774660147438975766967091200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G026082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G026082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G026082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G026082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((637035166195 : Int) * 1099511627776 - (1274070332389 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G026082P00LogUp - q11EdgeS001G026082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1274070332389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1274070332389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1274070332389 : Int) = (1 : Int) * 1099511627776 * (1274070332389 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G026082P00LogUp - q11EdgeS001G026082P00LogDown) / q11EdgeS001G026082P00LogDown) = N3.frac (1) (1274070332389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37745899868841025369995730233377125712171407085091911865906581766578817454591697284117157128889440659191076414950346168763373774660147438975766967091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2906434289900758953489671227970038679837198345552077213674806796026568944003560690877021098924486930757712883951176654994779780648831352801134056466022400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((152858415864869583019493679870042429101726373074087692608290438382479647867772719243630739873769776231607642418131670556795953766687790168 : Int) * 37745899868841025369995730233377125712171407085091911865906581766578817454591697284117157128889440659191076414950346168763373774660147438975766967091200000000000 - (139713906197738211308371892232055948283569132307786034124581931824091125662985572783449291982505587663512753246499793183772619630262850860313816053 : Int) * 1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625) * (2906434289900758953489671227970038679837198345552077213674806796026568944003560690877021098924486930757712883951176654994779780648831352801134056466022400000000000 : Int) = (428264996661913335923391828792478828948084059496250585858036920786171769407124397052775553209366759413126791103745047929419868503396327501679626217700322202470223 : Int) * 1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625 * 37745899868841025369995730233377125712171407085091911865906581766578817454591697284117157128889440659191076414950346168763373774660147438975766967091200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogP6) / ((1 : Rat) - (q11EdgeS001G026082P00LogY ^ 2))))) = N3.frac (428264996661913335923391828792478828948084059496250585858036920786171769407124397052775553209366759413126791103745047929419868503396327501679626217700322202470223) (2906434289900758953489671227970038679837198345552077213674806796026568944003560690877021098924486930757712883951176654994779780648831352801134056466022400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G026082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2906434289900758953489671227970038679837198345552077213674806796026568944003560690877021098924486930757712883951176654994779780648831352801134056466022400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (28383147362312099155172570585644908982785140093282004039793035117446962343784772371845909169184442683180789882335709521433396295398743679698574770176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((428264996661913335923391828792478828948084059496250585858036920786171769407124397052775553209366759413126791103745047929419868503396327501679626217700322202470223 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2906434289900758953489671227970038679837198345552077213674806796026568944003560690877021098924486930757712883951176654994779780648831352801134056466022400000000000) * (28383147362312099155172570585644908982785140093282004039793035117446962343784772371845909169184442683180789882335709521433396295398743679698574770176000000000000000000000 : Int) = (43529672497234657503739684289564764014714933114357644209307159945350630240898432712296941717335242129699932513152306154677021084604164238978832929959297898328718238579159 : Int) * 2906434289900758953489671227970038679837198345552077213674806796026568944003560690877021098924486930757712883951176654994779780648831352801134056466022400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogP6) / ((1 : Rat) - (q11EdgeS001G026082P00LogY ^ 2))))) + ((q11EdgeS001G026082P00LogK : Rat) * L2.lo)) = N3.frac (43529672497234657503739684289564764014714933114357644209307159945350630240898432712296941717335242129699932513152306154677021084604164238978832929959297898328718238579159) (28383147362312099155172570585644908982785140093282004039793035117446962343784772371845909169184442683180789882335709521433396295398743679698574770176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37745899868841025369995730233377125712171407085091911865906581766578817454591697284117157128889440659191076414950346168763373774660147438975766967091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (581286857980151790697934245594007735967439669110415442734961359205313788800712138175404219784897386151542576790235330998955956129766270560226811293204480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((152858415864869583019493679870042429101726373074087692608290438382479647867772719243630739873769776231607642418131670556795953766687790168 : Int) * 37745899868841025369995730233377125712171407085091911865906581766578817454591697284117157128889440659191076414950346168763373774660147438975766967091200000000000 + (139713906197738211308371892232055948283569132307786034124581931824091125662985572783449291982505587663512753246499793183772619630262850860313816053 : Int) * 1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625) * (581286857980151790697934245594007735967439669110415442734961359205313788800712138175404219784897386151542576790235330998955956129766270560226811293204480000000000 : Int) = (85652999332386970372989256095404063643897559222457251100882463967085391004925061417225530597515082120818419392849045778683965894309325697020537339346562106028477 : Int) * 1037378596972471795199693816485843596126982913562612324671186436819421107371777526604281322584630228538482063054100861966847643599072265625 * 37745899868841025369995730233377125712171407085091911865906581766578817454591697284117157128889440659191076414950346168763373774660147438975766967091200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogP6) / ((1 : Rat) - (q11EdgeS001G026082P00LogY ^ 2))))) = N3.frac (85652999332386970372989256095404063643897559222457251100882463967085391004925061417225530597515082120818419392849045778683965894309325697020537339346562106028477) (581286857980151790697934245594007735967439669110415442734961359205313788800712138175404219784897386151542576790235330998955956129766270560226811293204480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (581286857980151790697934245594007735967439669110415442734961359205313788800712138175404219784897386151542576790235330998955956129766270560226811293204480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1274070332389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (581286857980151790697934245594007735967439669110415442734961359205313788800712138175404219784897386151542576790235330998955956129766270560226811293204480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((85652999332386970372989256095404063643897559222457251100882463967085391004925061417225530597515082120818419392849045778683965894309325697020537339346562106028477 : Int) * 1274070332389 + (1 : Int) * 581286857980151790697934245594007735967439669110415442734961359205313788800712138175404219784897386151542576790235330998955956129766270560226811293204480000000000) * (581286857980151790697934245594007735967439669110415442734961359205313788800712138175404219784897386151542576790235330998955956129766270560226811293204480000000000 : Int) = (85652999332843214304900130307004969344354019909032500905877250760843013246170059450000072830106765521940683766488806299725883137786627033644939680906882106028477 : Int) * 581286857980151790697934245594007735967439669110415442734961359205313788800712138175404219784897386151542576790235330998955956129766270560226811293204480000000000 * 1274070332389 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogP6) / ((1 : Rat) - (q11EdgeS001G026082P00LogY ^ 2))))) + ((q11EdgeS001G026082P00LogUp - q11EdgeS001G026082P00LogDown) / q11EdgeS001G026082P00LogDown)) = N3.frac (85652999332843214304900130307004969344354019909032500905877250760843013246170059450000072830106765521940683766488806299725883137786627033644939680906882106028477) (581286857980151790697934245594007735967439669110415442734961359205313788800712138175404219784897386151542576790235330998955956129766270560226811293204480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G026082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (581286857980151790697934245594007735967439669110415442734961359205313788800712138175404219784897386151542576790235330998955956129766270560226811293204480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (28383147362312099155172570585644908982785140093282004039793035117446962343784772371845909169184442683180789882335709521433396295398743679698574770176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((85652999332843214304900130307004969344354019909032500905877250760843013246170059450000072830106765521940683766488806299725883137786627033644939680906882106028477 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 581286857980151790697934245594007735967439669110415442734961359205313788800712138175404219784897386151542576790235330998955956129766270560226811293204480000000000) * (28383147362312099155172570585644908982785140093282004039793035117446962343784772371845909169184442683180789882335709521433396295398743679698574770176000000000000000000000 : Int) = (43529672497257145156151028931384564167846430990381589483047626055791523319522217026645359186370146324800817961653751051461444648602593545390303943124647029513038845150761 : Int) * 581286857980151790697934245594007735967439669110415442734961359205313788800712138175404219784897386151542576790235330998955956129766270560226811293204480000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogP6) / ((1 : Rat) - (q11EdgeS001G026082P00LogY ^ 2))))) + ((q11EdgeS001G026082P00LogUp - q11EdgeS001G026082P00LogDown) / q11EdgeS001G026082P00LogDown)) + ((q11EdgeS001G026082P00LogK : Rat) * L2.hi)) = N3.frac (43529672497257145156151028931384564167846430990381589483047626055791523319522217026645359186370146324800817961653751051461444648602593545390303943124647029513038845150761) (28383147362312099155172570585644908982785140093282004039793035117446962343784772371845909169184442683180789882335709521433396295398743679698574770176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (28383147362312099155172570585644908982785140093282004039793035117446962343784772371845909169184442683180789882335709521433396295398743679698574770176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1686260528229 : Int) * 28383147362312099155172570585644908982785140093282004039793035117446962343784772371845909169184442683180789882335709521433396295398743679698574770176000000000000000000000 ≤ (43529672497234657503739684289564764014714933114357644209307159945350630240898432712296941717335242129699932513152306154677021084604164238978832929959297898328718238579159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16708762419549567186315706456627523872860074802860547702796883515744605349409076072160103048052871080566375215451053955220395516170987372864994319200740427830633519120384 rfl
  have hInt114 : (43529672497234657503739684289564764014714933114357644209307159945350630240898432712296941717335242129699932513152306154677021084604164238978832929959297898328718238579159 : Int) * 1099511627776 < ((1686260528229 : Int)+1) * 28383147362312099155172570585644908982785140093282004039793035117446962343784772371845909169184442683180789882335709521433396295398743679698574770176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11674384942762531968856864129017385109925065290421456336996151601702356994375696299685806121131571602614414666884655566213000779227756306833580450975259572169366480879615 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogP6) / ((1 : Rat) - (q11EdgeS001G026082P00LogY ^ 2))))) + ((q11EdgeS001G026082P00LogK : Rat) * L2.lo))) = N3.frac (1686260528229) 1099511627776 := root129_rdn_cert (1686260528229 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (28383147362312099155172570585644908982785140093282004039793035117446962343784772371845909169184442683180789882335709521433396295398743679698574770176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1686260528231 : Int)-1) * 28383147362312099155172570585644908982785140093282004039793035117446962343784772371845909169184442683180789882335709521433396295398743679698574770176000000000000000000000 < (43529672497257145156151028931384564167846430990381589483047626055791523319522217026645359186370146324800817961653751051461444648602593545390303943124647029513038845150761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13051050364895906687367285107609908334249645393500344914833586311106684383988867888475781194454072418121083684525205447551317020511410617239369016844453248032431235137535 rfl
  have hInt118 : (43529672497257145156151028931384564167846430990381589483047626055791523319522217026645359186370146324800817961653751051461444648602593545390303943124647029513038845150761 : Int) * 1099511627776 ≤ (1686260528231 : Int) * 28383147362312099155172570585644908982785140093282004039793035117446962343784772371845909169184442683180789882335709521433396295398743679698574770176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15332096997416192467805285478035000648535494699781659124959448806340277959795904483370127974730370265059706197810504073882079274887333062459205753331546751967568764862464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogP6) / ((1 : Rat) - (q11EdgeS001G026082P00LogY ^ 2))))) + ((q11EdgeS001G026082P00LogUp - q11EdgeS001G026082P00LogDown) / q11EdgeS001G026082P00LogDown)) + ((q11EdgeS001G026082P00LogK : Rat) * L2.hi))) = N3.frac (1686260528231) 1099511627776 := root129_rup_cert (1686260528231 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G026082P00LogPositive.lo = N3.frac (1686260528229) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G026082P00LogPositive.hi = N3.frac (1686260528231) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1686260528229 : Int) * 1099511627776 = (1686260528229 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogP6) / ((1 : Rat) - (q11EdgeS001G026082P00LogY ^ 2))))) + ((q11EdgeS001G026082P00LogK : Rat) * L2.lo))) = q11EdgeS001G026082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1686260528231 : Int) * 1099511627776 = (1686260528231 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P00LogY * q11EdgeS001G026082P00LogP6) / ((1 : Rat) - (q11EdgeS001G026082P00LogY ^ 2))))) + ((q11EdgeS001G026082P00LogUp - q11EdgeS001G026082P00LogDown) / q11EdgeS001G026082P00LogDown)) + ((q11EdgeS001G026082P00LogK : Rat) * L2.hi))) = q11EdgeS001G026082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G026082P00LogValue : QI := ⟨((1686260528229 : Rat) / 1099511627776), ((1686260528231 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082P00LogValue_exact : logI q11EdgeS001G026082P00LogArgument = q11EdgeS001G026082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082P00LogArgument q11EdgeS001G026082P00LogK q11EdgeS001G026082P00LogPositive q11EdgeS001G026082P00LogValue q11EdgeS001G026082P00LogK_exact q11EdgeS001G026082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P00LogArgument = N3.frac (116480757809137968314162702129106977860907361) (25130470502197057979084271764086584025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt7 : (0 : Int) * 25130470502197057979084271764086584025000000 < (116480757809137968314162702129106977860907361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116480757809137968314162702129106977860907360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P00LogPositive.lo = N3.frac (1686260528229) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G026082P00LogPositive.hi = N3.frac (1686260528231) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G026082P00LogValue.lo = N3.frac (1686260528229) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G026082P00LogValue.hi = N3.frac (1686260528231) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1686260528229 : Int) * 1099511627776 = (1686260528229 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G026082P00LogPositive.lo = q11EdgeS001G026082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1686260528231 : Int) * 1099511627776 = (1686260528231 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G026082P00LogPositive.hi = q11EdgeS001G026082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082P00AtanMagnitude : Rat := ((3592261788402907339077 : Rat) / 194837539550000000000)
def q11EdgeS001G026082P00AtanReduced : Rat := ((194837539550000000000 : Rat) / 3592261788402907339077)
def q11EdgeS001G026082P00AtanRatio : Rat := ((194837539550000000000 : Rat) / 3592261788402907339077)
def q11EdgeS001G026082P00AtanDown : Rat := ((59635447771 : Rat) / 1099511627776)
def q11EdgeS001G026082P00AtanUp : Rat := ((14908861943 : Rat) / 274877906944)
def q11EdgeS001G026082P00AtanIndex : Nat := 0
theorem q11EdgeS001G026082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082P00AtanArgument = q11EdgeS001G026082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082P00AtanArgument = N3.frac (3592261788402907339077) (194837539550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt5 : (0 : Int) * 194837539550000000000 ≤ (3592261788402907339077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3592261788402907339077 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082P00AtanMagnitude = N3.frac (3592261788402907339077) (194837539550000000000) := rfl
  have hInt8 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3592261788402907339077 : Int) * 194837539550000000000 = (3592261788402907339077 : Int) * 194837539550000000000 := rfl
  have hBridge11 : q11EdgeS001G026082P00AtanArgument = q11EdgeS001G026082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082P00AtanMagnitude = q11EdgeS001G026082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G026082P00AtanMagnitude = N3.frac (3592261788402907339077) (194837539550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt5 : (1 : Int) * 194837539550000000000 < (3592261788402907339077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3397424248852907339076 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3592261788402907339077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3592261788402907339077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 194837539550000000000 * (3592261788402907339077 : Int) = (194837539550000000000 : Int) * 1 * (3592261788402907339077 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082P00AtanMagnitude) = N3.frac (194837539550000000000) (3592261788402907339077) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082P00AtanReduced = N3.frac (194837539550000000000) (3592261788402907339077) := rfl
  have hInt14 : (3592261788402907339077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3592261788402907339077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (194837539550000000000 : Int) * 3592261788402907339077 = (194837539550000000000 : Int) * 3592261788402907339077 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082P00AtanMagnitude) = q11EdgeS001G026082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082P00AtanIndex_exact : atIdx q11EdgeS001G026082P00AtanReduced = q11EdgeS001G026082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G026082P00AtanReduced = N3.frac (194837539550000000000) (3592261788402907339077) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3592261788402907339077 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3592261788402907339076 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (194837539550000000000 : Int) * 8 < (1 : Int) * 3592261788402907339077 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033561472002907339076 rfl
  have hBridge13 : q11EdgeS001G026082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082P00AtanIndex]
theorem q11EdgeS001G026082P00AtanRatio_exact : (q11EdgeS001G026082P00AtanReduced - (q11EdgeS001G026082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082P00AtanReduced * ((q11EdgeS001G026082P00AtanIndex : Rat) / 4)) = q11EdgeS001G026082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G026082P00AtanReduced = N3.frac (194837539550000000000) (3592261788402907339077) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3592261788402907339077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3592261788402907339077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((194837539550000000000 : Int) * 1 - (0 : Int) * 3592261788402907339077) * (3592261788402907339077 : Int) = (194837539550000000000 : Int) * 3592261788402907339077 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082P00AtanReduced - ((q11EdgeS001G026082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (194837539550000000000) (3592261788402907339077) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3592261788402907339077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194837539550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592261788402907339077 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082P00AtanReduced * ((q11EdgeS001G026082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082P00AtanReduced * ((q11EdgeS001G026082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3592261788402907339077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3592261788402907339077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (194837539550000000000 : Int) * 1 * (3592261788402907339077 : Int) = (194837539550000000000 : Int) * 3592261788402907339077 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P00AtanReduced - ((q11EdgeS001G026082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P00AtanReduced * ((q11EdgeS001G026082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (194837539550000000000) (3592261788402907339077) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082P00AtanRatio = N3.frac (194837539550000000000) (3592261788402907339077) := rfl
  have hInt35 : (3592261788402907339077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3592261788402907339077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (194837539550000000000 : Int) * 3592261788402907339077 = (194837539550000000000 : Int) * 3592261788402907339077 := rfl
  have hBridge38 : ((q11EdgeS001G026082P00AtanReduced - ((q11EdgeS001G026082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P00AtanReduced * ((q11EdgeS001G026082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082P00AtanDown_exact : rdn q11EdgeS001G026082P00AtanRatio = q11EdgeS001G026082P00AtanDown := by
  have hBridge1 : q11EdgeS001G026082P00AtanRatio = N3.frac (194837539550000000000) (3592261788402907339077) := rfl
  have hInt2 : 0 < (3592261788402907339077 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59635447771 : Int) * 3592261788402907339077 ≤ (194837539550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430644416720979152633 rfl
  have hInt4 : (194837539550000000000 : Int) * 1099511627776 < ((59635447771 : Int)+1) * 3592261788402907339077 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3161617371681928186443 rfl
  have hBridge5 : (rdn q11EdgeS001G026082P00AtanRatio) = N3.frac (59635447771) 1099511627776 := root129_rdn_cert (59635447771 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59635447771 : Int) * 1099511627776 = (59635447771 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082P00AtanRatio) = q11EdgeS001G026082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082P00AtanUp_exact : rup q11EdgeS001G026082P00AtanRatio = q11EdgeS001G026082P00AtanUp := by
  have hBridge1 : q11EdgeS001G026082P00AtanRatio = N3.frac (194837539550000000000) (3592261788402907339077) := rfl
  have hInt2 : 0 < (3592261788402907339077 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59635447772 : Int)-1) * 3592261788402907339077 < (194837539550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430644416720979152632 rfl
  have hInt4 : (194837539550000000000 : Int) * 1099511627776 ≤ (59635447772 : Int) * 3592261788402907339077 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3161617371681928186444 rfl
  have hBridge5 : (rup q11EdgeS001G026082P00AtanRatio) = N3.frac (59635447772) 1099511627776 := root129_rup_cert (59635447772 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P00AtanUp = N3.frac (14908861943) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59635447772 : Int) * 274877906944 = (14908861943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082P00AtanRatio) = q11EdgeS001G026082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082P00AtanH0 : Rat := ((8938737444414594628514416600754811037977332652726216006632053950807447828074463972296111962622640634827025297399147106243293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G026082P00AtanH1 : Rat := ((2462719626874782139180109876441613285628792494254201677000193445262059052563520695108716670982159067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G026082P00AtanH2 : Rat := ((1221858044391893060360252520629330723627297598978985372547736477380385413293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G026082P00AtanH3 : Rat := ((144358404525631647304989211831156433017835152540495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G026082P00AtanH4 : Rat := ((13266176536083291901951967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G026082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P00AtanP1 : Rat := ((3556386630847668868441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G026082P00AtanP2 : Rat := ((12647885868072033361500145198184045365770481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G026082P00AtanP3 : Rat := ((44980772209698542425712608655701268792541467700331503583390290121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G026082P00AtanP4 : Rat := ((159969016931776252893889632269289103890075276130737418217875673981262066139334770971361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G026082P00AtanP5 : Rat := ((568911673166013443511505842884874804908194595414903686758824278028843733906622537618067980053209473287718201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G026082P00AtanP6 : Rat := ((2023269868580788695140090270403041416801543393482302719910373911963034300253058807121809041511156499478101786436194333464550194641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G026082P00AtanH6_exact : hsum (-q11EdgeS001G026082P00AtanDown ^ 2) 6 0 = q11EdgeS001G026082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge8 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (-3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082P00AtanH5_exact : hsum (-q11EdgeS001G026082P00AtanDown ^ 2) 5 1 = q11EdgeS001G026082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge8 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (-3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3556386630847668868441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH6)) = q11EdgeS001G026082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P00AtanDown ^ 2) 5 0 q11EdgeS001G026082P00AtanH6 q11EdgeS001G026082P00AtanH5 q11EdgeS001G026082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_51d0381a5f2572cc : q11EdgeS001G026082P00AtanH4 = N3.frac (13266176536083291901951967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanH4_exact : hsum (-q11EdgeS001G026082P00AtanDown ^ 2) 4 2 = q11EdgeS001G026082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge8 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (-3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P00AtanH4 = N3.frac (13266176536083291901951967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51d0381a5f2572cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3556386630847668868441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3556386630847668868441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH5) = N3.frac (-3556386630847668868441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3556386630847668868441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13266176536083291901951967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH5)) = N3.frac (13266176536083291901951967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13266176536083291901951967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13266176536083291901951967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH5)) = q11EdgeS001G026082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P00AtanDown ^ 2) 4 1 q11EdgeS001G026082P00AtanH5 q11EdgeS001G026082P00AtanH4 q11EdgeS001G026082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5ccc70027a7077f2 : q11EdgeS001G026082P00AtanH3 = N3.frac (144358404525631647304989211831156433017835152540495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanH3_exact : hsum (-q11EdgeS001G026082P00AtanDown ^ 2) 3 3 = q11EdgeS001G026082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge8 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (-3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P00AtanH3 = N3.frac (144358404525631647304989211831156433017835152540495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ccc70027a7077f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P00AtanH4 = N3.frac (13266176536083291901951967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51d0381a5f2572cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3556386630847668868441 : Int) * (13266176536083291901951967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-47179652875391656739369515393655132586024173447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH4) = N3.frac (-47179652875391656739369515393655132586024173447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-47179652875391656739369515393655132586024173447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144358404525631647304989211831156433017835152540495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH4)) = N3.frac (144358404525631647304989211831156433017835152540495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144358404525631647304989211831156433017835152540495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144358404525631647304989211831156433017835152540495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH4)) = q11EdgeS001G026082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P00AtanDown ^ 2) 3 2 q11EdgeS001G026082P00AtanH4 q11EdgeS001G026082P00AtanH3 q11EdgeS001G026082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f64ef86847f2ce93 : q11EdgeS001G026082P00AtanH2 = N3.frac (1221858044391893060360252520629330723627297598978985372547736477380385413293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanH2_exact : hsum (-q11EdgeS001G026082P00AtanDown ^ 2) 2 4 = q11EdgeS001G026082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge8 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (-3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P00AtanH2 = N3.frac (1221858044391893060360252520629330723627297598978985372547736477380385413293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f64ef86847f2ce93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P00AtanH3 = N3.frac (144358404525631647304989211831156433017835152540495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ccc70027a7077f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3556386630847668868441 : Int) * (144358404525631647304989211831156433017835152540495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-513394299905456008194529477102361568229748311163713086107324023080018295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH3) = N3.frac (-513394299905456008194529477102361568229748311163713086107324023080018295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-513394299905456008194529477102361568229748311163713086107324023080018295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221858044391893060360252520629330723627297598978985372547736477380385413293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH3)) = N3.frac (1221858044391893060360252520629330723627297598978985372547736477380385413293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221858044391893060360252520629330723627297598978985372547736477380385413293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221858044391893060360252520629330723627297598978985372547736477380385413293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH3)) = q11EdgeS001G026082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P00AtanDown ^ 2) 2 3 q11EdgeS001G026082P00AtanH3 q11EdgeS001G026082P00AtanH2 q11EdgeS001G026082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_62a31e55c53ec111 : q11EdgeS001G026082P00AtanH1 = N3.frac (2462719626874782139180109876441613285628792494254201677000193445262059052563520695108716670982159067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanH1_exact : hsum (-q11EdgeS001G026082P00AtanDown ^ 2) 1 5 = q11EdgeS001G026082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge8 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (-3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P00AtanH1 = N3.frac (2462719626874782139180109876441613285628792494254201677000193445262059052563520695108716670982159067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62a31e55c53ec111
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P00AtanH2 = N3.frac (1221858044391893060360252520629330723627297598978985372547736477380385413293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f64ef86847f2ce93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3556386630847668868441 : Int) * (1221858044391893060360252520629330723627297598978985372547736477380385413293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4345399613869005986140194184219406737331229067732272288639611772604730713119140167804539429586213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH2) = N3.frac (-4345399613869005986140194184219406737331229067732272288639611772604730713119140167804539429586213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4345399613869005986140194184219406737331229067732272288639611772604730713119140167804539429586213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462719626874782139180109876441613285628792494254201677000193445262059052563520695108716670982159067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH2)) = N3.frac (2462719626874782139180109876441613285628792494254201677000193445262059052563520695108716670982159067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462719626874782139180109876441613285628792494254201677000193445262059052563520695108716670982159067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462719626874782139180109876441613285628792494254201677000193445262059052563520695108716670982159067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH2)) = q11EdgeS001G026082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P00AtanDown ^ 2) 1 4 q11EdgeS001G026082P00AtanH2 q11EdgeS001G026082P00AtanH1 q11EdgeS001G026082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bafb0a87b74dbfe9 : q11EdgeS001G026082P00AtanH0 = N3.frac (8938737444414594628514416600754811037977332652726216006632053950807447828074463972296111962622640634827025297399147106243293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanH0_exact : hsum (-q11EdgeS001G026082P00AtanDown ^ 2) 0 6 = q11EdgeS001G026082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge8 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (-3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P00AtanH0 = N3.frac (8938737444414594628514416600754811037977332652726216006632053950807447828074463972296111962622640634827025297399147106243293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bafb0a87b74dbfe9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P00AtanH1 = N3.frac (2462719626874782139180109876441613285628792494254201677000193445262059052563520695108716670982159067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62a31e55c53ec111
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3556386630847668868441 : Int) * (2462719626874782139180109876441613285628792494254201677000193445262059052563520695108716670982159067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8758383156543634643343330235625106575097919427043465326180719605896182213890767095609186493036951098379193486422958304547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH1) = N3.frac (-8758383156543634643343330235625106575097919427043465326180719605896182213890767095609186493036951098379193486422958304547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8758383156543634643343330235625106575097919427043465326180719605896182213890767095609186493036951098379193486422958304547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938737444414594628514416600754811037977332652726216006632053950807447828074463972296111962622640634827025297399147106243293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH1)) = N3.frac (8938737444414594628514416600754811037977332652726216006632053950807447828074463972296111962622640634827025297399147106243293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938737444414594628514416600754811037977332652726216006632053950807447828074463972296111962622640634827025297399147106243293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938737444414594628514416600754811037977332652726216006632053950807447828074463972296111962622640634827025297399147106243293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P00AtanDown ^ 2)) * q11EdgeS001G026082P00AtanH1)) = q11EdgeS001G026082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P00AtanDown ^ 2) 0 5 q11EdgeS001G026082P00AtanH1 q11EdgeS001G026082P00AtanH0 q11EdgeS001G026082P00AtanH1_exact hBridge33
theorem q11EdgeS001G026082P00AtanP0_exact : (q11EdgeS001G026082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G026082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5694fc5252c6e752 : q11EdgeS001G026082P00AtanP1 = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanP1_exact : (q11EdgeS001G026082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G026082P00AtanP1 = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5694fc5252c6e752
  have hBridge2 : q11EdgeS001G026082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge10 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3556386630847668868441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P00AtanP0 * (q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3556386630847668868441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3556386630847668868441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P00AtanP0 * (q11EdgeS001G026082P00AtanDown ^ 2)) = q11EdgeS001G026082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P00AtanDown ^ 2) 0 q11EdgeS001G026082P00AtanP0 q11EdgeS001G026082P00AtanP1 q11EdgeS001G026082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f25c05a56eff47e8 : q11EdgeS001G026082P00AtanP2 = N3.frac (12647885868072033361500145198184045365770481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanP2_exact : (q11EdgeS001G026082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G026082P00AtanP2 = N3.frac (12647885868072033361500145198184045365770481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f25c05a56eff47e8
  have hBridge2 : q11EdgeS001G026082P00AtanP1 = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5694fc5252c6e752
  have hBridge3 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge10 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3556386630847668868441 : Int) * (3556386630847668868441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12647885868072033361500145198184045365770481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P00AtanP1 * (q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (12647885868072033361500145198184045365770481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12647885868072033361500145198184045365770481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12647885868072033361500145198184045365770481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P00AtanP1 * (q11EdgeS001G026082P00AtanDown ^ 2)) = q11EdgeS001G026082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P00AtanDown ^ 2) 1 q11EdgeS001G026082P00AtanP1 q11EdgeS001G026082P00AtanP2 q11EdgeS001G026082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f51b94b07808007b : q11EdgeS001G026082P00AtanP3 = N3.frac (44980772209698542425712608655701268792541467700331503583390290121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanP3_exact : (q11EdgeS001G026082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G026082P00AtanP3 = N3.frac (44980772209698542425712608655701268792541467700331503583390290121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f51b94b07808007b
  have hBridge2 : q11EdgeS001G026082P00AtanP2 = N3.frac (12647885868072033361500145198184045365770481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f25c05a56eff47e8
  have hBridge3 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge10 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12647885868072033361500145198184045365770481 : Int) * (3556386630847668868441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (44980772209698542425712608655701268792541467700331503583390290121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P00AtanP2 * (q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (44980772209698542425712608655701268792541467700331503583390290121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44980772209698542425712608655701268792541467700331503583390290121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (44980772209698542425712608655701268792541467700331503583390290121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P00AtanP2 * (q11EdgeS001G026082P00AtanDown ^ 2)) = q11EdgeS001G026082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P00AtanDown ^ 2) 2 q11EdgeS001G026082P00AtanP2 q11EdgeS001G026082P00AtanP3 q11EdgeS001G026082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_23a884754f7b7f1b : q11EdgeS001G026082P00AtanP4 = N3.frac (159969016931776252893889632269289103890075276130737418217875673981262066139334770971361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanP4_exact : (q11EdgeS001G026082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G026082P00AtanP4 = N3.frac (159969016931776252893889632269289103890075276130737418217875673981262066139334770971361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23a884754f7b7f1b
  have hBridge2 : q11EdgeS001G026082P00AtanP3 = N3.frac (44980772209698542425712608655701268792541467700331503583390290121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f51b94b07808007b
  have hBridge3 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge10 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44980772209698542425712608655701268792541467700331503583390290121 : Int) * (3556386630847668868441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (159969016931776252893889632269289103890075276130737418217875673981262066139334770971361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P00AtanP3 * (q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (159969016931776252893889632269289103890075276130737418217875673981262066139334770971361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159969016931776252893889632269289103890075276130737418217875673981262066139334770971361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (159969016931776252893889632269289103890075276130737418217875673981262066139334770971361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P00AtanP3 * (q11EdgeS001G026082P00AtanDown ^ 2)) = q11EdgeS001G026082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P00AtanDown ^ 2) 3 q11EdgeS001G026082P00AtanP3 q11EdgeS001G026082P00AtanP4 q11EdgeS001G026082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e54edfe3a077f186 : q11EdgeS001G026082P00AtanP5 = N3.frac (568911673166013443511505842884874804908194595414903686758824278028843733906622537618067980053209473287718201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanP5_exact : (q11EdgeS001G026082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G026082P00AtanP5 = N3.frac (568911673166013443511505842884874804908194595414903686758824278028843733906622537618067980053209473287718201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e54edfe3a077f186
  have hBridge2 : q11EdgeS001G026082P00AtanP4 = N3.frac (159969016931776252893889632269289103890075276130737418217875673981262066139334770971361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23a884754f7b7f1b
  have hBridge3 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge10 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159969016931776252893889632269289103890075276130737418217875673981262066139334770971361 : Int) * (3556386630847668868441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (568911673166013443511505842884874804908194595414903686758824278028843733906622537618067980053209473287718201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P00AtanP4 * (q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (568911673166013443511505842884874804908194595414903686758824278028843733906622537618067980053209473287718201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (568911673166013443511505842884874804908194595414903686758824278028843733906622537618067980053209473287718201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (568911673166013443511505842884874804908194595414903686758824278028843733906622537618067980053209473287718201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P00AtanP4 * (q11EdgeS001G026082P00AtanDown ^ 2)) = q11EdgeS001G026082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P00AtanDown ^ 2) 4 q11EdgeS001G026082P00AtanP4 q11EdgeS001G026082P00AtanP5 q11EdgeS001G026082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b39786c776f30c14 : q11EdgeS001G026082P00AtanP6 = N3.frac (2023269868580788695140090270403041416801543393482302719910373911963034300253058807121809041511156499478101786436194333464550194641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanP6_exact : (q11EdgeS001G026082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G026082P00AtanP6 = N3.frac (2023269868580788695140090270403041416801543393482302719910373911963034300253058807121809041511156499478101786436194333464550194641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b39786c776f30c14
  have hBridge2 : q11EdgeS001G026082P00AtanP5 = N3.frac (568911673166013443511505842884874804908194595414903686758824278028843733906622537618067980053209473287718201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e54edfe3a077f186
  have hBridge3 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59635447771 : Int) * (59635447771 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3556386630847668868441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P00AtanDown ^ 2) = (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanDown) := pow_two q11EdgeS001G026082P00AtanDown
  have hBridge10 : (q11EdgeS001G026082P00AtanDown ^ 2) = N3.frac (3556386630847668868441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (568911673166013443511505842884874804908194595414903686758824278028843733906622537618067980053209473287718201 : Int) * (3556386630847668868441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2023269868580788695140090270403041416801543393482302719910373911963034300253058807121809041511156499478101786436194333464550194641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P00AtanP5 * (q11EdgeS001G026082P00AtanDown ^ 2)) = N3.frac (2023269868580788695140090270403041416801543393482302719910373911963034300253058807121809041511156499478101786436194333464550194641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2023269868580788695140090270403041416801543393482302719910373911963034300253058807121809041511156499478101786436194333464550194641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2023269868580788695140090270403041416801543393482302719910373911963034300253058807121809041511156499478101786436194333464550194641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P00AtanP5 * (q11EdgeS001G026082P00AtanDown ^ 2)) = q11EdgeS001G026082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P00AtanDown ^ 2) 5 q11EdgeS001G026082P00AtanP5 q11EdgeS001G026082P00AtanP6 q11EdgeS001G026082P00AtanP5_exact hBridge19
def q11EdgeS001G026082P00AtanSeries : QI := ⟨((8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949 : Rat) / (45045 * 2 ^ 520)), ((8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G026082P00AtanShifted : QI := ⟨((8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949 : Rat) / (45045 * 2 ^ 520)), ((8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G026082P00AtanPositive : QI := ⟨((4472483066352702586472934716705603029178116725974682665990878429727079929695539387541714196212770916768960905922014209228377886063582295577255241792857001960866726530657718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4472483066355384700127761369176582970092883224206202263394572554018715839180866751814468543162898219244972064651351953379094524549119251137870197417579107489535959714727030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G026082P00AtanValue : QI := ⟨((833765876705 : Rat) / 549755813888), ((416882938353 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_60f8d86a9273ff58 : q11EdgeS001G026082P00AtanSeries.lo = N3.frac (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc080a6da8203e1b : q11EdgeS001G026082P00AtanSeries.hi = N3.frac (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanSeries_exact : atser q11EdgeS001G026082P00AtanRatio = q11EdgeS001G026082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082P00AtanRatio q11EdgeS001G026082P00AtanDown q11EdgeS001G026082P00AtanUp q11EdgeS001G026082P00AtanH0 q11EdgeS001G026082P00AtanP6 q11EdgeS001G026082P00AtanSeries
    q11EdgeS001G026082P00AtanDown_exact q11EdgeS001G026082P00AtanUp_exact q11EdgeS001G026082P00AtanH0_exact q11EdgeS001G026082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P00AtanDown = N3.frac (59635447771) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082P00AtanUp = N3.frac (14908861943) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G026082P00AtanH0 = N3.frac (8938737444414594628514416600754811037977332652726216006632053950807447828074463972296111962622640634827025297399147106243293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bafb0a87b74dbfe9
  have hBridge7 : q11EdgeS001G026082P00AtanP6 = N3.frac (2023269868580788695140090270403041416801543393482302719910373911963034300253058807121809041511156499478101786436194333464550194641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b39786c776f30c14
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (59635447771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59635447771 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (59635447771 : Int) * (8938737444414594628514416600754811037977332652726216006632053950807447828074463972296111962622640634827025297399147106243293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (533065610005068573638908638514848892832271518893547135425970042997831758228942083718685975893350789760329350742342579394317687720549903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanH0) = N3.frac (533065610005068573638908638514848892832271518893547135425970042997831758228942083718685975893350789760329350742342579394317687720549903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59635447771 : Int) * (2023269868580788695140090270403041416801543393482302719910373911963034300253058807121809041511156499478101786436194333464550194641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (120658604574387658123014094848845843531218282914203965666026345227952484095422820575104205930074144338433527843237463397331340612521239595211 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanP6) = N3.frac (120658604574387658123014094848845843531218282914203965666026345227952484095422820575104205930074144338433527843237463397331340612521239595211) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (120658604574387658123014094848845843531218282914203965666026345227952484095422820575104205930074144338433527843237463397331340612521239595211 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (120658604574387658123014094848845843531218282914203965666026345227952484095422820575104205930074144338433527843237463397331340612521239595211 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanP6) / (13 : Rat)) = N3.frac (120658604574387658123014094848845843531218282914203965666026345227952484095422820575104205930074144338433527843237463397331340612521239595211) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((533065610005068573638908638514848892832271518893547135425970042997831758228942083718685975893350789760329350742342579394317687720549903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (120658604574387658123014094848845843531218282914203965666026345227952484095422820575104205930074144338433527843237463397331340612521239595211 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanH0) - ((q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanP6) / (13 : Rat))) = N3.frac (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((533065610005068573638908638514848892832271518893547135425970042997831758228942083718685975893350789760329350742342579394317687720549903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (120658604574387658123014094848845843531218282914203965666026345227952484095422820575104205930074144338433527843237463397331340612521239595211 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8377678133288747759312171974048576380342690043990950061598481767765083107395956889335054309395127765215943854730255086337862824120371504310719286341518411318179 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanH0) + ((q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanP6) / (13 : Rat))) = N3.frac (8377678133288747759312171974048576380342690043990950061598481767765083107395956889335054309395127765215943854730255086337862824120371504310719286341518411318179) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14908861943 : Int) * 1099511627776 - (59635447771 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G026082P00AtanUp - q11EdgeS001G026082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8377678133288747759312171974048576380342690043990950061598481767765083107395956889335054309395127765215943854730255086337862824120371504310719286341518411318179 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanH0) + ((q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P00AtanUp - q11EdgeS001G026082P00AtanDown)) = N3.frac (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082P00AtanSeries.lo = N3.frac (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60f8d86a9273ff58
  have hBridge52 : q11EdgeS001G026082P00AtanSeries.hi = N3.frac (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc080a6da8203e1b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanH0) - ((q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanP6) / (13 : Rat))) = q11EdgeS001G026082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanH0) + ((q11EdgeS001G026082P00AtanDown * q11EdgeS001G026082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P00AtanUp - q11EdgeS001G026082P00AtanDown)) = q11EdgeS001G026082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6265967559a0feee : q11EdgeS001G026082P00AtanShifted.lo = N3.frac (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0357f6c1985498db : q11EdgeS001G026082P00AtanShifted.hi = N3.frac (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanShifted_exact : atanS q11EdgeS001G026082P00AtanReduced = q11EdgeS001G026082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082P00AtanReduced q11EdgeS001G026082P00AtanRatio q11EdgeS001G026082P00AtanIndex q11EdgeS001G026082P00AtanSeries q11EdgeS001G026082P00AtanShifted
    q11EdgeS001G026082P00AtanIndex_exact q11EdgeS001G026082P00AtanRatio_exact q11EdgeS001G026082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P00AtanSeries.lo = N3.frac (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60f8d86a9273ff58
  have hBridge5 : q11EdgeS001G026082P00AtanSeries.hi = N3.frac (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc080a6da8203e1b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082P00AtanSeries.lo) = N3.frac (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082P00AtanSeries.hi) = N3.frac (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082P00AtanShifted.lo = N3.frac (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6265967559a0feee
  have hBridge17 : q11EdgeS001G026082P00AtanShifted.hi = N3.frac (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0357f6c1985498db
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082P00AtanSeries.lo) = q11EdgeS001G026082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082P00AtanSeries.hi) = q11EdgeS001G026082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_25f1836332c3ec53 : q11EdgeS001G026082P00AtanPositive.lo = N3.frac (4472483066352702586472934716705603029178116725974682665990878429727079929695539387541714196212770916768960905922014209228377886063582295577255241792857001960866726530657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a35ba90bb472fd1e : q11EdgeS001G026082P00AtanPositive.hi = N3.frac (4472483066355384700127761369176582970092883224206202263394572554018715839180866751814468543162898219244972064651351953379094524549119251137870197417579107489535959714727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P00AtanPositive_exact : atanP q11EdgeS001G026082P00AtanMagnitude = q11EdgeS001G026082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082P00AtanMagnitude q11EdgeS001G026082P00AtanReduced q11EdgeS001G026082P00AtanShifted q11EdgeS001G026082P00AtanPositive
    q11EdgeS001G026082P00AtanReduced_exact q11EdgeS001G026082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P00AtanMagnitude = N3.frac (3592261788402907339077) (194837539550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt7 : (1 : Int) * 194837539550000000000 < (3592261788402907339077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3397424248852907339076 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082P00AtanShifted.lo = N3.frac (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6265967559a0feee
  have hBridge24 : q11EdgeS001G026082P00AtanShifted.hi = N3.frac (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0357f6c1985498db
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8377678133429366922761155844111160427558723220233395664934825393255533832642281759310190651753446953628438850571149490450226585448696958375192827153140252296099 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4472483066352702586472934716705603029178116725974682665990878429727079929695539387541714196212770916768960905922014209228377886063582295577255241792857001960866726530657718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P00AtanShifted.hi) = N3.frac (4472483066352702586472934716705603029178116725974682665990878429727079929695539387541714196212770916768960905922014209228377886063582295577255241792857001960866726530657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8377678133288746923148042273542105587855012741489254390255781172331601041833384459624339528114981179743796759316434820993514870484750160804528841569328016505949 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4472483066355384700127761369176582970092883224206202263394572554018715839180866751814468543162898219244972064651351953379094524549119251137870197417579107489535959714727030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P00AtanShifted.lo) = N3.frac (4472483066355384700127761369176582970092883224206202263394572554018715839180866751814468543162898219244972064651351953379094524549119251137870197417579107489535959714727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082P00AtanPositive.lo = N3.frac (4472483066352702586472934716705603029178116725974682665990878429727079929695539387541714196212770916768960905922014209228377886063582295577255241792857001960866726530657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25f1836332c3ec53
  have hBridge46 : q11EdgeS001G026082P00AtanPositive.hi = N3.frac (4472483066355384700127761369176582970092883224206202263394572554018715839180866751814468543162898219244972064651351953379094524549119251137870197417579107489535959714727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a35ba90bb472fd1e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4472483066352702586472934716705603029178116725974682665990878429727079929695539387541714196212770916768960905922014209228377886063582295577255241792857001960866726530657718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4472483066352702586472934716705603029178116725974682665990878429727079929695539387541714196212770916768960905922014209228377886063582295577255241792857001960866726530657718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P00AtanShifted.hi) = q11EdgeS001G026082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4472483066355384700127761369176582970092883224206202263394572554018715839180866751814468543162898219244972064651351953379094524549119251137870197417579107489535959714727030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4472483066355384700127761369176582970092883224206202263394572554018715839180866751814468543162898219244972064651351953379094524549119251137870197417579107489535959714727030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P00AtanShifted.lo) = q11EdgeS001G026082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082P00AtanValue_exact : atanI q11EdgeS001G026082P00AtanArgument = q11EdgeS001G026082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082P00AtanArgument q11EdgeS001G026082P00AtanMagnitude q11EdgeS001G026082P00AtanPositive q11EdgeS001G026082P00AtanValue
    q11EdgeS001G026082P00AtanMagnitude_exact q11EdgeS001G026082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P00AtanArgument = N3.frac (3592261788402907339077) (194837539550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt7 : (0 : Int) * 194837539550000000000 ≤ (3592261788402907339077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3592261788402907339077 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P00AtanPositive.lo = N3.frac (4472483066352702586472934716705603029178116725974682665990878429727079929695539387541714196212770916768960905922014209228377886063582295577255241792857001960866726530657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25f1836332c3ec53
  have hBridge10 : q11EdgeS001G026082P00AtanPositive.hi = N3.frac (4472483066355384700127761369176582970092883224206202263394572554018715839180866751814468543162898219244972064651351953379094524549119251137870197417579107489535959714727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a35ba90bb472fd1e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1667531753410 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4472483066352702586472934716705603029178116725974682665990878429727079929695539387541714196212770916768960905922014209228377886063582295577255241792857001960866726530657718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1281725560862895989193465436606803576787005946407638747365792911555346876910261952088670442444700458827980162517872622108541142031906984872420095005859395520112748749737951232 rfl
  have hInt13 : (4472483066352702586472934716705603029178116725974682665990878429727079929695539387541714196212770916768960905922014209228377886063582295577255241792857001960866726530657718057 : Int) * 1099511627776 < ((1667531753410 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1667272037790738221501417161265180499444966872872558321479704281962460060270709354405667583731706596349253651212646245863662684390281165729323575499409442879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G026082P00AtanPositive.lo) = N3.frac (1667531753410) 1099511627776 := root129_rdn_cert (1667531753410 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1667531753412 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4472483066355384700127761369176582970092883224206202263394572554018715839180866751814468543162898219244972064651351953379094524549119251137870197417579107489535959714727030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1281743112707951035974790275774034446044570978507351674023757498184028619501129107708663852087237729684801226417627612296002757464843328778885661977748170425878453218101428223 rfl
  have hInt17 : (4472483066355384700127761369176582970092883224206202263394572554018715839180866751814468543162898219244972064651351953379094524549119251137870197417579107489535959714727030999 : Int) * 1099511627776 ≤ (1667531753412 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1667254485945683174720092322097949630187401840772845394821739695333778317679842198785674174089169325492432587312891255676201068957344821822858008527520667974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G026082P00AtanPositive.hi) = N3.frac (1667531753412) 1099511627776 := root129_rup_cert (1667531753412 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082P00AtanValue.lo = N3.frac (833765876705) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G026082P00AtanValue.hi = N3.frac (416882938353) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667531753410 : Int) * 549755813888 = (833765876705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082P00AtanPositive.lo) = q11EdgeS001G026082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667531753412 : Int) * 274877906944 = (416882938353 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082P00AtanPositive.hi) = q11EdgeS001G026082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082P00 : EV := ⟨⟨((-44590635561 : Rat) / 137438953472), ((-356725084485 : Rat) / 1099511627776)⟩, ⟨((1686260528229 : Rat) / 2199023255552), ((1686260528231 : Rat) / 2199023255552)⟩, ⟨((833765876705 : Rat) / 549755813888), ((416882938353 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G026082P00AtU_exact : edge q11EdgeS001G026082P00U q11EdgeS001G026082Y = q11EdgeS001G026082P00 := by
  refine q11Edge082_exact q11EdgeS001G026082P00U q11EdgeS001G026082Y q11EdgeS001G026082P00LogArgument q11EdgeS001G026082P00AtanArgument q11EdgeS001G026082P00LogValue q11EdgeS001G026082P00AtanValue q11EdgeS001G026082P00
    q11EdgeS001G026082P00LogArgument_exact q11EdgeS001G026082P00AtanArgument_exact q11EdgeS001G026082P00LogValue_exact q11EdgeS001G026082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P00U = N3.frac (10776785365208722017231) (5013030071942223845000) := rfl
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
  have hInt17 : 0 < (5013030071942223845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5013030071942223844999 rfl
  have hInt18 : (0 : Int) * 5013030071942223845000 ≤ (10776785365208722017231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10776785365208722017231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082P00LogValue.lo = N3.frac (1686260528229) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G026082P00LogValue.hi = N3.frac (1686260528231) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1686260528229 : Int) * (2199023255552 : Int) = (1686260528229 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.lo) = N3.frac (1686260528229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1686260528231 : Int) * (2199023255552 : Int) = (1686260528231 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.hi) = N3.frac (1686260528231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082P00AtanValue.lo = N3.frac (833765876705) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G026082P00AtanValue.hi = N3.frac (416882938353) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1686260528229 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-512762727323 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.lo) - (1 : Rat)) = N3.frac (-512762727323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10776785365208722017231 : Int) * (-512762727323 : Int) * (11023769708982465851282623037440000 : Int) = (-5525933855639016898702725760502613 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5525933855639016898702725760502613) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (833765876705 : Int) * (4306160042571275723157274624 : Int) = (761479181146644661794140625 : Int) * 1002606014388444769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082P00AtanValue.lo) = N3.frac (761479181146644661794140625) (4306160042571275723157274624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5525933855639016898702725760502613 : Int) * 4306160042571275723157274624 + (761479181146644661794140625 : Int) * 11023769708982465851282623037440000) * (11023769708982465851282623037440000 : Int) = (-3576547151903606564509725760502613 : Int) * 11023769708982465851282623037440000 * 4306160042571275723157274624 := rfl
  have hBridge57 : ((q11EdgeS001G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P00AtanValue.lo)) = N3.frac (-3576547151903606564509725760502613) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1686260528231 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-512762727321 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.hi) - (1 : Rat)) = N3.frac (-512762727321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10776785365208722017231 : Int) * (-512762727321 : Int) * (11023769708982465851282623037440000 : Int) = (-5525933855617463327972308316468151 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5525933855617463327972308316468151) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153080021285637861578637312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (416882938353 : Int) * (2153080021285637861578637312 : Int) = (380739590573778981380390625 : Int) * 1002606014388444769 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082P00AtanValue.hi) = N3.frac (380739590573778981380390625) (2153080021285637861578637312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153080021285637861578637312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5525933855617463327972308316468151 : Int) * 2153080021285637861578637312 + (380739590573778981380390625 : Int) * 11023769708982465851282623037440000) * (11023769708982465851282623037440000 : Int) = (-3576547151879714943304708316468151 : Int) * 11023769708982465851282623037440000 * 2153080021285637861578637312 := rfl
  have hBridge77 : ((q11EdgeS001G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P00AtanValue.hi)) = N3.frac (-3576547151879714943304708316468151) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11023769708982465851282623037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-356725084488 : Int) * 11023769708982465851282623037440000 ≤ (-3576547151903606564509725760502613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5874112520200823883451639699341312 rfl
  have hInt80 : (-3576547151903606564509725760502613 : Int) * 1099511627776 < ((-356725084488 : Int)+1) * 11023769708982465851282623037440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5149657188781641967830983338098687 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P00AtanValue.lo))) = N3.frac (-356725084488) 1099511627776 := root129_rdn_cert (-356725084488 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11023769708982465851282623037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-356725084485 : Int)-1) * 11023769708982465851282623037440000 < (-3576547151879714943304708316468151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10095688423572220689692687884877823 rfl
  have hInt84 : (-3576547151879714943304708316468151 : Int) * 1099511627776 ≤ (-356725084485 : Int) * 11023769708982465851282623037440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928081285410245161589935152562176 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P00AtanValue.hi))) = N3.frac (-356725084485) 1099511627776 := root129_rup_cert (-356725084485 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082P00.g.lo = N3.frac (-44590635561) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-356725084488 : Int) * 137438953472 = (-44590635561 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P00AtanValue.lo))) = q11EdgeS001G026082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082P00.g.hi = N3.frac (-356725084485) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-356725084485 : Int) * 1099511627776 = (-356725084485 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P00AtanValue.hi))) = q11EdgeS001G026082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082P00.l.lo = N3.frac (1686260528229) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1686260528229 : Int) * 2199023255552 = (1686260528229 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.lo) = q11EdgeS001G026082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082P00.l.hi = N3.frac (1686260528231) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1686260528231 : Int) * 2199023255552 = (1686260528231 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P00LogValue.hi) = q11EdgeS001G026082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082P00.a.lo = N3.frac (833765876705) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (833765876705 : Int) * 549755813888 = (833765876705 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G026082P00AtanValue.lo = q11EdgeS001G026082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082P00.a.hi = N3.frac (416882938353) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (416882938353 : Int) * 274877906944 = (416882938353 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G026082P00AtanValue.hi = q11EdgeS001G026082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082P00_exact : edge (q11EdgeS001G026082X - pinnedEdge 0) q11EdgeS001G026082Y = q11EdgeS001G026082P00 := by
  rw [q11EdgeS001G026082P00U_exact]
  exact q11EdgeS001G026082P00AtU_exact

end Li2Lean.P0.Q11Data
end
