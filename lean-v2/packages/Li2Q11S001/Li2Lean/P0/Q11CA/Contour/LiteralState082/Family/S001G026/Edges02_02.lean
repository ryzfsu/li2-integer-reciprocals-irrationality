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
def q11EdgeS001G026082P02U : Rat := ((9523527847223166055981 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082P02LogArgument : Rat := ((91039237658196192034152731894356114825872361 : Rat) / 25130470502197057979084271764086584025000000)
def q11EdgeS001G026082P02AtanArgument : Rat := ((9523527847223166055981 : Rat) / 584512618650000000000)
theorem q11EdgeS001G026082P02U_exact : q11EdgeS001G026082X - pinnedEdge 2 = q11EdgeS001G026082P02U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 32 - (16 : Int) * 5013030071942223845000) * (5013030071942223845000 : Int) = (9523527847223166055981 : Int) * 5013030071942223845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G026082X - pinnedEdge 2) = N3.frac (9523527847223166055981) (5013030071942223845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082P02U = N3.frac (9523527847223166055981) (5013030071942223845000) := rfl
  have hInt9 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9523527847223166055981 : Int) * 5013030071942223845000 = (9523527847223166055981 : Int) * 5013030071942223845000 := rfl
  have hBridge12 : (q11EdgeS001G026082X - pinnedEdge 2) = q11EdgeS001G026082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082P02LogArgument_exact : q11EdgeS001G026082P02U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082P02LogArgument := by
  have hBridge1 : q11EdgeS001G026082P02U = N3.frac (9523527847223166055981) (5013030071942223845000) := rfl
  have hInt2 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9523527847223166055981 : Int) * (9523527847223166055981 : Int) * (25130470502197057979084271764086584025000000 : Int) = (90697582656835111706330231894356114825872361 : Int) * 5013030071942223845000 * 5013030071942223845000 := rfl
  have hBridge6 : (q11EdgeS001G026082P02U * q11EdgeS001G026082P02U) = N3.frac (90697582656835111706330231894356114825872361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02U ^ 2) = (q11EdgeS001G026082P02U * q11EdgeS001G026082P02U) := pow_two q11EdgeS001G026082P02U
  have hBridge8 : (q11EdgeS001G026082P02U ^ 2) = N3.frac (90697582656835111706330231894356114825872361) (25130470502197057979084271764086584025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90697582656835111706330231894356114825872361 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 25130470502197057979084271764086584025000000) * (25130470502197057979084271764086584025000000 : Int) = (91039237658196192034152731894356114825872361 : Int) * 25130470502197057979084271764086584025000000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082P02U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (91039237658196192034152731894356114825872361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082P02LogArgument = N3.frac (91039237658196192034152731894356114825872361) (25130470502197057979084271764086584025000000) := rfl
  have hInt23 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91039237658196192034152731894356114825872361 : Int) * 25130470502197057979084271764086584025000000 = (91039237658196192034152731894356114825872361 : Int) * 25130470502197057979084271764086584025000000 := rfl
  have hBridge26 : ((q11EdgeS001G026082P02U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082P02AtanArgument_exact : q11EdgeS001G026082P02U / q11EdgeS001G026082Y = q11EdgeS001G026082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G026082P02U = N3.frac (9523527847223166055981) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9523527847223166055981 : Int) * 1002606014388444769 * (584512618650000000000 : Int) = (9523527847223166055981 : Int) * 5013030071942223845000 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082P02U / q11EdgeS001G026082Y) = N3.frac (9523527847223166055981) (584512618650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082P02AtanArgument = N3.frac (9523527847223166055981) (584512618650000000000) := rfl
  have hInt10 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9523527847223166055981 : Int) * 584512618650000000000 = (9523527847223166055981 : Int) * 584512618650000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082P02U / q11EdgeS001G026082Y) = q11EdgeS001G026082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082P02LogK : Int := 2
def q11EdgeS001G026082P02LogDown : Rat := ((497895077115 : Rat) / 549755813888)
def q11EdgeS001G026082P02LogUp : Rat := ((995790154231 : Rat) / 1099511627776)
def q11EdgeS001G026082P02LogY : Rat := ((-51860736773 : Rat) / 1047650891003)
theorem q11EdgeS001G026082P02LogK_exact : logRed q11EdgeS001G026082P02LogArgument = q11EdgeS001G026082P02LogK := by
  have hBridge1 : q11EdgeS001G026082P02LogArgument = N3.frac (91039237658196192034152731894356114825872361) (25130470502197057979084271764086584025000000) := rfl
  have hInt2 : (25130470502197057979084271764086584025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1477644070137606092017248484582493168401241 : Int) * 91039237658196192034152731894356114825872361 + (-5353007205484711341847544614166832231879100 : Int) * 25130470502197057979084271764086584025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082P02LogArgument.num = (91039237658196192034152731894356114825872361 : Int) ∧ q11EdgeS001G026082P02LogArgument.den = (25130470502197057979084271764086584025000000 : Nat) := N3.canonical hInt2 (1477644070137606092017248484582493168401241) (-5353007205484711341847544614166832231879100) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91039237658196192034152731894356114825872361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91039237658196192034152731894356114825872361 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91039237658196192034152731894356114825872361 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (91039237658196192034152731894356114825872361 : Int) * 1 * (100521882008788231916337087056346336100000000 : Int) = (91039237658196192034152731894356114825872361 : Int) * 25130470502197057979084271764086584025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082P02LogArgument / pow2z (2 : Int)) = N3.frac (91039237658196192034152731894356114825872361) (100521882008788231916337087056346336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (91039237658196192034152731894356114825872361 : Int) * 3 ≤ (4 : Int) * 100521882008788231916337087056346336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128969815060564351562890152542316999922382917 rfl
  have hBridge42 : (q11EdgeS001G026082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100521882008788231916337087056346336100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100521882008788231916337087056346336099999999 rfl
  have hInt45 : (2 : Int) * 100521882008788231916337087056346336100000000 ≤ (91039237658196192034152731894356114825872361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72073948957012112269784021570375672277617083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G026082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G026082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91039237658196192034152731894356114825872361 : Int) - (Nat.log2 25130470502197057979084271764086584025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G026082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G026082P02LogDown_exact : rdn (q11EdgeS001G026082P02LogArgument / pow2z q11EdgeS001G026082P02LogK) = q11EdgeS001G026082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G026082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P02LogArgument = N3.frac (91039237658196192034152731894356114825872361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100521882008788231916337087056346336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91039237658196192034152731894356114825872361 : Int) * 1 * (100521882008788231916337087056346336100000000 : Int) = (91039237658196192034152731894356114825872361 : Int) * 25130470502197057979084271764086584025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P02LogArgument / pow2z q11EdgeS001G026082P02LogK) = N3.frac (91039237658196192034152731894356114825872361) (100521882008788231916337087056346336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100521882008788231916337087056346336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (995790154230 : Int) * 100521882008788231916337087056346336100000000 ≤ (91039237658196192034152731894356114825872361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28317736057638453652749154299669739318299136 rfl
  have hInt18 : (91039237658196192034152731894356114825872361 : Int) * 1099511627776 < ((995790154230 : Int)+1) * 100521882008788231916337087056346336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72204145951149778263587932756676596781700863 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082P02LogArgument / pow2z q11EdgeS001G026082P02LogK)) = N3.frac (995790154230) 1099511627776 := root129_rdn_cert (995790154230 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P02LogDown = N3.frac (497895077115) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995790154230 : Int) * 549755813888 = (497895077115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082P02LogArgument / pow2z q11EdgeS001G026082P02LogK)) = q11EdgeS001G026082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P02LogUp_exact : rup (q11EdgeS001G026082P02LogArgument / pow2z q11EdgeS001G026082P02LogK) = q11EdgeS001G026082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G026082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P02LogArgument = N3.frac (91039237658196192034152731894356114825872361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100521882008788231916337087056346336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91039237658196192034152731894356114825872361 : Int) * 1 * (100521882008788231916337087056346336100000000 : Int) = (91039237658196192034152731894356114825872361 : Int) * 25130470502197057979084271764086584025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P02LogArgument / pow2z q11EdgeS001G026082P02LogK) = N3.frac (91039237658196192034152731894356114825872361) (100521882008788231916337087056346336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100521882008788231916337087056346336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((995790154231 : Int)-1) * 100521882008788231916337087056346336100000000 < (91039237658196192034152731894356114825872361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28317736057638453652749154299669739318299135 rfl
  have hInt18 : (91039237658196192034152731894356114825872361 : Int) * 1099511627776 ≤ (995790154231 : Int) * 100521882008788231916337087056346336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72204145951149778263587932756676596781700864 rfl
  have hBridge19 : (rup (q11EdgeS001G026082P02LogArgument / pow2z q11EdgeS001G026082P02LogK)) = N3.frac (995790154231) 1099511627776 := root129_rup_cert (995790154231 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P02LogUp = N3.frac (995790154231) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995790154231 : Int) * 1099511627776 = (995790154231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082P02LogArgument / pow2z q11EdgeS001G026082P02LogK)) = q11EdgeS001G026082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P02LogY_exact : logCoordinate q11EdgeS001G026082P02LogDown = q11EdgeS001G026082P02LogY := by
  have hBridge1 : q11EdgeS001G026082P02LogDown = N3.frac (497895077115) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((497895077115 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-51860736773 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082P02LogDown - (1 : Rat)) = N3.frac (-51860736773) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((497895077115 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1047650891003 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082P02LogDown + (1 : Rat)) = N3.frac (1047650891003) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51860736773 : Int) * 549755813888 * (1047650891003 : Int) = (-51860736773 : Int) * 549755813888 * (1047650891003 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082P02LogDown - (1 : Rat)) / (q11EdgeS001G026082P02LogDown + (1 : Rat))) = N3.frac (-51860736773) (1047650891003) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082P02LogDown = ((q11EdgeS001G026082P02LogDown - (1 : Rat)) / (q11EdgeS001G026082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082P02LogDown = N3.frac (-51860736773) (1047650891003) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt23 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51860736773 : Int) * 1047650891003 = (-51860736773 : Int) * 1047650891003 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082P02LogDown = q11EdgeS001G026082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082P02LogH0 : Rat := ((5523625433568083866094723231098626315136126977068536768706966077788701472601139734044061232600366040380951767094446733171212 : Rat) / 5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785)
def q11EdgeS001G026082P02LogH1 : Rat := ((1678625648400739354110764282205693747855475690855041340422474667774645762601565362583763492250392963 : Rat) / 5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865)
def q11EdgeS001G026082P02LogH2 : Rat := ((917896452560082504945480298518753139014351970690586528792161852898933203552 : Rat) / 4581447972785355062097158935843448857303948603181808196203547925634782795985)
def q11EdgeS001G026082P02LogH3 : Rat := ((119489606525141915072761470094067884588850621385599 : Rat) / 834832948960926301736249196541831926709434068060133)
def q11EdgeS001G026082P02LogH4 : Rat := ((12097502107780923199887860 : Rat) / 108659666552518598848254891)
def q11EdgeS001G026082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P02LogP1 : Rat := ((2689536018638394453529 : Rat) / 1097572389419379786346009)
def q11EdgeS001G026082P02LogP2 : Rat := ((7233603995553266077322892893340590540553841 : Rat) / 1204665150015766669172076762686626156867870228081)
def q11EdgeS001G026082P02LogP3 : Rat := ((19455038490607113622283911696039432268135209019156154038196954889 : Rat) / 1322207207153060623981864050748470088688008254886524731949075880414078729)
def q11EdgeS001G026082P02LogP4 : Rat := ((52325026764484175439747817228767470557502663267430514013755243001818783610835019853281 : Rat) / 1451218123662509613766609046123579520263666419924329183570325085041901041425399306061366960942561)
def q11EdgeS001G026082P02LogP5 : Rat := ((140730044159298199903435917439077028856487533533448443439821878067524912775593584867470848877669189752678649 : Rat) / 1592816943556969653160323728977592807946007800617755894223863516586942357732152353769140949310521935986778111260720589049)
def q11EdgeS001G026082P02LogP6 : Rat := ((378498522671004317879042234458779362868938915393166719113923638059673241868283335083771061841593298186303103828481174792301002321 : Rat) / 1748231898647496569296902925001399367556213288468009773504112528514063066665315208929146023912120392618903351781761986462852466401374233810255441)
theorem q11EdgeS001G026082P02LogH6_exact : hsum (q11EdgeS001G026082P02LogY ^ 2) 6 0 = q11EdgeS001G026082P02LogH6 := by
  have hBridge1 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt2 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge6 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge8 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082P02LogH5_exact : hsum (q11EdgeS001G026082P02LogY ^ 2) 5 1 = q11EdgeS001G026082P02LogH5 := by
  have hBridge1 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt2 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge6 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge8 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2689536018638394453529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1097572389419379786346009 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH6)) = q11EdgeS001G026082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P02LogY ^ 2) 5 0 q11EdgeS001G026082P02LogH6 q11EdgeS001G026082P02LogH5 q11EdgeS001G026082P02LogH6_exact hBridge32
theorem q11EdgeS001G026082P02LogH4_exact : hsum (q11EdgeS001G026082P02LogY ^ 2) 4 2 = q11EdgeS001G026082P02LogH4 := by
  have hBridge1 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt2 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge6 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge8 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P02LogH4 = N3.frac (12097502107780923199887860) (108659666552518598848254891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12073296283613177649806099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2689536018638394453529 : Int) * (1 : Int) * (12073296283613177649806099 : Int) = (2689536018638394453529 : Int) * 1097572389419379786346009 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH5) = N3.frac (2689536018638394453529) (12073296283613177649806099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12073296283613177649806099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108659666552518598848254891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12073296283613177649806099 + (2689536018638394453529 : Int) * 9) * (108659666552518598848254891 : Int) = (12097502107780923199887860 : Int) * 9 * 12073296283613177649806099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH5)) = N3.frac (12097502107780923199887860) (108659666552518598848254891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108659666552518598848254891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108659666552518598848254891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12097502107780923199887860 : Int) * 108659666552518598848254891 = (12097502107780923199887860 : Int) * 108659666552518598848254891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH5)) = q11EdgeS001G026082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P02LogY ^ 2) 4 1 q11EdgeS001G026082P02LogH5 q11EdgeS001G026082P02LogH4 q11EdgeS001G026082P02LogH5_exact hBridge32
theorem q11EdgeS001G026082P02LogH3_exact : hsum (q11EdgeS001G026082P02LogY ^ 2) 3 3 = q11EdgeS001G026082P02LogH3 := by
  have hBridge1 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt2 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge6 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge8 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P02LogH3 = N3.frac (119489606525141915072761470094067884588850621385599) (834832948960926301736249196541831926709434068060133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P02LogH4 = N3.frac (12097502107780923199887860) (108659666552518598848254891) := rfl
  have hInt19 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108659666552518598848254891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119261849851560900248035599505975989529919152580019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2689536018638394453529 : Int) * (12097502107780923199887860 : Int) * (119261849851560900248035599505975989529919152580019 : Int) = (32536667654430689246552941155985008418781257940 : Int) * 1097572389419379786346009 * 108659666552518598848254891 := rfl
  have hBridge23 : ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH4) = N3.frac (32536667654430689246552941155985008418781257940) (119261849851560900248035599505975989529919152580019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119261849851560900248035599505975989529919152580019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (834832948960926301736249196541831926709434068060133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119261849851560900248035599505975989529919152580019 + (32536667654430689246552941155985008418781257940 : Int) * 7) * (834832948960926301736249196541831926709434068060133 : Int) = (119489606525141915072761470094067884588850621385599 : Int) * 7 * 119261849851560900248035599505975989529919152580019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH4)) = N3.frac (119489606525141915072761470094067884588850621385599) (834832948960926301736249196541831926709434068060133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (834832948960926301736249196541831926709434068060133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (834832948960926301736249196541831926709434068060133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119489606525141915072761470094067884588850621385599 : Int) * 834832948960926301736249196541831926709434068060133 = (119489606525141915072761470094067884588850621385599 : Int) * 834832948960926301736249196541831926709434068060133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH4)) = q11EdgeS001G026082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P02LogY ^ 2) 3 2 q11EdgeS001G026082P02LogH4 q11EdgeS001G026082P02LogH3 q11EdgeS001G026082P02LogH4_exact hBridge32
theorem q11EdgeS001G026082P02LogH2_exact : hsum (q11EdgeS001G026082P02LogY ^ 2) 2 4 = q11EdgeS001G026082P02LogH2 := by
  have hBridge1 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt2 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge6 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge8 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P02LogH2 = N3.frac (917896452560082504945480298518753139014351970690586528792161852898933203552) (4581447972785355062097158935843448857303948603181808196203547925634782795985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P02LogH3 = N3.frac (119489606525141915072761470094067884588850621385599) (834832948960926301736249196541831926709434068060133) := rfl
  have hInt19 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (834832948960926301736249196541831926709434068060133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916289594557071012419431787168689771460789720636361639240709585126956559197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2689536018638394453529 : Int) * (119489606525141915072761470094067884588850621385599 : Int) * (916289594557071012419431787168689771460789720636361639240709585126956559197 : Int) = (321371600602298505209702270012673510712450010844977910290453554395328871 : Int) * 1097572389419379786346009 * 834832948960926301736249196541831926709434068060133 := rfl
  have hBridge23 : ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH3) = N3.frac (321371600602298505209702270012673510712450010844977910290453554395328871) (916289594557071012419431787168689771460789720636361639240709585126956559197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916289594557071012419431787168689771460789720636361639240709585126956559197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4581447972785355062097158935843448857303948603181808196203547925634782795985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 916289594557071012419431787168689771460789720636361639240709585126956559197 + (321371600602298505209702270012673510712450010844977910290453554395328871 : Int) * 5) * (4581447972785355062097158935843448857303948603181808196203547925634782795985 : Int) = (917896452560082504945480298518753139014351970690586528792161852898933203552 : Int) * 5 * 916289594557071012419431787168689771460789720636361639240709585126956559197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH3)) = N3.frac (917896452560082504945480298518753139014351970690586528792161852898933203552) (4581447972785355062097158935843448857303948603181808196203547925634782795985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4581447972785355062097158935843448857303948603181808196203547925634782795985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4581447972785355062097158935843448857303948603181808196203547925634782795985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (917896452560082504945480298518753139014351970690586528792161852898933203552 : Int) * 4581447972785355062097158935843448857303948603181808196203547925634782795985 = (917896452560082504945480298518753139014351970690586528792161852898933203552 : Int) * 4581447972785355062097158935843448857303948603181808196203547925634782795985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH3)) = q11EdgeS001G026082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P02LogY ^ 2) 2 3 q11EdgeS001G026082P02LogH3 q11EdgeS001G026082P02LogH2 q11EdgeS001G026082P02LogH3_exact hBridge32
theorem q11EdgeS001G026082P02LogH1_exact : hsum (q11EdgeS001G026082P02LogY ^ 2) 1 5 = q11EdgeS001G026082P02LogH1 := by
  have hBridge1 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt2 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge6 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge8 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P02LogH1 = N3.frac (1678625648400739354110764282205693747855475690855041340422474667774645762601565362583763492250392963) (5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P02LogH2 = N3.frac (917896452560082504945480298518753139014351970690586528792161852898933203552) (4581447972785355062097158935843448857303948603181808196203547925634782795985) := rfl
  have hInt19 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4581447972785355062097158935843448857303948603181808196203547925634782795985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2689536018638394453529 : Int) * (917896452560082504945480298518753139014351970690586528792161852898933203552 : Int) * (5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 : Int) = (2468715570540750210330833932959401950940975842441133398749194551250059755229164082884652361735008 : Int) * 1097572389419379786346009 * 4581447972785355062097158935843448857303948603181808196203547925634782795985 := rfl
  have hBridge23 : ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH2) = N3.frac (2468715570540750210330833932959401950940975842441133398749194551250059755229164082884652361735008) (5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 + (2468715570540750210330833932959401950940975842441133398749194551250059755229164082884652361735008 : Int) * 3) * (5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 : Int) = (1678625648400739354110764282205693747855475690855041340422474667774645762601565362583763492250392963 : Int) * 3 * 5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH2)) = N3.frac (1678625648400739354110764282205693747855475690855041340422474667774645762601565362583763492250392963) (5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1678625648400739354110764282205693747855475690855041340422474667774645762601565362583763492250392963 : Int) * 5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 = (1678625648400739354110764282205693747855475690855041340422474667774645762601565362583763492250392963 : Int) * 5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH2)) = q11EdgeS001G026082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P02LogY ^ 2) 1 4 q11EdgeS001G026082P02LogH2 q11EdgeS001G026082P02LogH1 q11EdgeS001G026082P02LogH2_exact hBridge32
theorem q11EdgeS001G026082P02LogH0_exact : hsum (q11EdgeS001G026082P02LogY ^ 2) 0 6 = q11EdgeS001G026082P02LogH0 := by
  have hBridge1 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt2 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge6 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge8 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P02LogH0 = N3.frac (5523625433568083866094723231098626315136126977068536768706966077788701472601139734044061232600366040380951767094446733171212) (5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P02LogH1 = N3.frac (1678625648400739354110764282205693747855475690855041340422474667774645762601565362583763492250392963) (5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865) := rfl
  have hInt19 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2689536018638394453529 : Int) * (1678625648400739354110764282205693747855475690855041340422474667774645762601565362583763492250392963 : Int) * (5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 : Int) = (4514724143184017894201510191267235603209947928012595221278992814946203059231828233987843239407532186765611576049892116427 : Int) * 1097572389419379786346009 * 5028470798490595811701300344818203037713604145037800621071176419670187108539008595502636519665973865 := rfl
  have hBridge23 : ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH1) = N3.frac (4514724143184017894201510191267235603209947928012595221278992814946203059231828233987843239407532186765611576049892116427) (5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 + (4514724143184017894201510191267235603209947928012595221278992814946203059231828233987843239407532186765611576049892116427 : Int) * 1) * (5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 : Int) = (5523625433568083866094723231098626315136126977068536768706966077788701472601139734044061232600366040380951767094446733171212 : Int) * 1 * 5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH1)) = N3.frac (5523625433568083866094723231098626315136126977068536768706966077788701472601139734044061232600366040380951767094446733171212) (5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5523625433568083866094723231098626315136126977068536768706966077788701472601139734044061232600366040380951767094446733171212 : Int) * 5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 = (5523625433568083866094723231098626315136126977068536768706966077788701472601139734044061232600366040380951767094446733171212 : Int) * 5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P02LogY ^ 2) * q11EdgeS001G026082P02LogH1)) = q11EdgeS001G026082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P02LogY ^ 2) 0 5 q11EdgeS001G026082P02LogH1 q11EdgeS001G026082P02LogH0 q11EdgeS001G026082P02LogH1_exact hBridge32
theorem q11EdgeS001G026082P02LogP0_exact : (q11EdgeS001G026082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P02LogP0 := by
  have hBridge1 : q11EdgeS001G026082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082P02LogP1_exact : (q11EdgeS001G026082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P02LogP1 := by
  have hBridge1 : q11EdgeS001G026082P02LogP1 = N3.frac (2689536018638394453529) (1097572389419379786346009) := rfl
  have hBridge2 : q11EdgeS001G026082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt4 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge8 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge10 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2689536018638394453529 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1 * 1097572389419379786346009 := rfl
  have hBridge15 : (q11EdgeS001G026082P02LogP0 * (q11EdgeS001G026082P02LogY ^ 2)) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2689536018638394453529 : Int) * 1097572389419379786346009 = (2689536018638394453529 : Int) * 1097572389419379786346009 := rfl
  have hBridge19 : (q11EdgeS001G026082P02LogP0 * (q11EdgeS001G026082P02LogY ^ 2)) = q11EdgeS001G026082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P02LogY ^ 2) 0 q11EdgeS001G026082P02LogP0 q11EdgeS001G026082P02LogP1 q11EdgeS001G026082P02LogP0_exact hBridge19
theorem q11EdgeS001G026082P02LogP2_exact : (q11EdgeS001G026082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P02LogP2 := by
  have hBridge1 : q11EdgeS001G026082P02LogP2 = N3.frac (7233603995553266077322892893340590540553841) (1204665150015766669172076762686626156867870228081) := rfl
  have hBridge2 : q11EdgeS001G026082P02LogP1 = N3.frac (2689536018638394453529) (1097572389419379786346009) := rfl
  have hBridge3 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt4 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge8 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge10 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge9.trans hBridge8
  have hInt11 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1204665150015766669172076762686626156867870228081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2689536018638394453529 : Int) * (2689536018638394453529 : Int) * (1204665150015766669172076762686626156867870228081 : Int) = (7233603995553266077322892893340590540553841 : Int) * 1097572389419379786346009 * 1097572389419379786346009 := rfl
  have hBridge15 : (q11EdgeS001G026082P02LogP1 * (q11EdgeS001G026082P02LogY ^ 2)) = N3.frac (7233603995553266077322892893340590540553841) (1204665150015766669172076762686626156867870228081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1204665150015766669172076762686626156867870228081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1204665150015766669172076762686626156867870228081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7233603995553266077322892893340590540553841 : Int) * 1204665150015766669172076762686626156867870228081 = (7233603995553266077322892893340590540553841 : Int) * 1204665150015766669172076762686626156867870228081 := rfl
  have hBridge19 : (q11EdgeS001G026082P02LogP1 * (q11EdgeS001G026082P02LogY ^ 2)) = q11EdgeS001G026082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P02LogY ^ 2) 1 q11EdgeS001G026082P02LogP1 q11EdgeS001G026082P02LogP2 q11EdgeS001G026082P02LogP1_exact hBridge19
theorem q11EdgeS001G026082P02LogP3_exact : (q11EdgeS001G026082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P02LogP3 := by
  have hBridge1 : q11EdgeS001G026082P02LogP3 = N3.frac (19455038490607113622283911696039432268135209019156154038196954889) (1322207207153060623981864050748470088688008254886524731949075880414078729) := rfl
  have hBridge2 : q11EdgeS001G026082P02LogP2 = N3.frac (7233603995553266077322892893340590540553841) (1204665150015766669172076762686626156867870228081) := rfl
  have hBridge3 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt4 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge8 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge10 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge9.trans hBridge8
  have hInt11 : (1204665150015766669172076762686626156867870228081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1322207207153060623981864050748470088688008254886524731949075880414078729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7233603995553266077322892893340590540553841 : Int) * (2689536018638394453529 : Int) * (1322207207153060623981864050748470088688008254886524731949075880414078729 : Int) = (19455038490607113622283911696039432268135209019156154038196954889 : Int) * 1204665150015766669172076762686626156867870228081 * 1097572389419379786346009 := rfl
  have hBridge15 : (q11EdgeS001G026082P02LogP2 * (q11EdgeS001G026082P02LogY ^ 2)) = N3.frac (19455038490607113622283911696039432268135209019156154038196954889) (1322207207153060623981864050748470088688008254886524731949075880414078729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1322207207153060623981864050748470088688008254886524731949075880414078729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1322207207153060623981864050748470088688008254886524731949075880414078729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19455038490607113622283911696039432268135209019156154038196954889 : Int) * 1322207207153060623981864050748470088688008254886524731949075880414078729 = (19455038490607113622283911696039432268135209019156154038196954889 : Int) * 1322207207153060623981864050748470088688008254886524731949075880414078729 := rfl
  have hBridge19 : (q11EdgeS001G026082P02LogP2 * (q11EdgeS001G026082P02LogY ^ 2)) = q11EdgeS001G026082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P02LogY ^ 2) 2 q11EdgeS001G026082P02LogP2 q11EdgeS001G026082P02LogP3 q11EdgeS001G026082P02LogP2_exact hBridge19
theorem q11EdgeS001G026082P02LogP4_exact : (q11EdgeS001G026082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P02LogP4 := by
  have hBridge1 : q11EdgeS001G026082P02LogP4 = N3.frac (52325026764484175439747817228767470557502663267430514013755243001818783610835019853281) (1451218123662509613766609046123579520263666419924329183570325085041901041425399306061366960942561) := rfl
  have hBridge2 : q11EdgeS001G026082P02LogP3 = N3.frac (19455038490607113622283911696039432268135209019156154038196954889) (1322207207153060623981864050748470088688008254886524731949075880414078729) := rfl
  have hBridge3 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt4 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge8 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge10 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge9.trans hBridge8
  have hInt11 : (1322207207153060623981864050748470088688008254886524731949075880414078729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1451218123662509613766609046123579520263666419924329183570325085041901041425399306061366960942561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19455038490607113622283911696039432268135209019156154038196954889 : Int) * (2689536018638394453529 : Int) * (1451218123662509613766609046123579520263666419924329183570325085041901041425399306061366960942561 : Int) = (52325026764484175439747817228767470557502663267430514013755243001818783610835019853281 : Int) * 1322207207153060623981864050748470088688008254886524731949075880414078729 * 1097572389419379786346009 := rfl
  have hBridge15 : (q11EdgeS001G026082P02LogP3 * (q11EdgeS001G026082P02LogY ^ 2)) = N3.frac (52325026764484175439747817228767470557502663267430514013755243001818783610835019853281) (1451218123662509613766609046123579520263666419924329183570325085041901041425399306061366960942561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1451218123662509613766609046123579520263666419924329183570325085041901041425399306061366960942561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1451218123662509613766609046123579520263666419924329183570325085041901041425399306061366960942561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52325026764484175439747817228767470557502663267430514013755243001818783610835019853281 : Int) * 1451218123662509613766609046123579520263666419924329183570325085041901041425399306061366960942561 = (52325026764484175439747817228767470557502663267430514013755243001818783610835019853281 : Int) * 1451218123662509613766609046123579520263666419924329183570325085041901041425399306061366960942561 := rfl
  have hBridge19 : (q11EdgeS001G026082P02LogP3 * (q11EdgeS001G026082P02LogY ^ 2)) = q11EdgeS001G026082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P02LogY ^ 2) 3 q11EdgeS001G026082P02LogP3 q11EdgeS001G026082P02LogP4 q11EdgeS001G026082P02LogP3_exact hBridge19
theorem q11EdgeS001G026082P02LogP5_exact : (q11EdgeS001G026082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P02LogP5 := by
  have hBridge1 : q11EdgeS001G026082P02LogP5 = N3.frac (140730044159298199903435917439077028856487533533448443439821878067524912775593584867470848877669189752678649) (1592816943556969653160323728977592807946007800617755894223863516586942357732152353769140949310521935986778111260720589049) := rfl
  have hBridge2 : q11EdgeS001G026082P02LogP4 = N3.frac (52325026764484175439747817228767470557502663267430514013755243001818783610835019853281) (1451218123662509613766609046123579520263666419924329183570325085041901041425399306061366960942561) := rfl
  have hBridge3 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt4 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge8 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge10 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge9.trans hBridge8
  have hInt11 : (1451218123662509613766609046123579520263666419924329183570325085041901041425399306061366960942561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1592816943556969653160323728977592807946007800617755894223863516586942357732152353769140949310521935986778111260720589049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52325026764484175439747817228767470557502663267430514013755243001818783610835019853281 : Int) * (2689536018638394453529 : Int) * (1592816943556969653160323728977592807946007800617755894223863516586942357732152353769140949310521935986778111260720589049 : Int) = (140730044159298199903435917439077028856487533533448443439821878067524912775593584867470848877669189752678649 : Int) * 1451218123662509613766609046123579520263666419924329183570325085041901041425399306061366960942561 * 1097572389419379786346009 := rfl
  have hBridge15 : (q11EdgeS001G026082P02LogP4 * (q11EdgeS001G026082P02LogY ^ 2)) = N3.frac (140730044159298199903435917439077028856487533533448443439821878067524912775593584867470848877669189752678649) (1592816943556969653160323728977592807946007800617755894223863516586942357732152353769140949310521935986778111260720589049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1592816943556969653160323728977592807946007800617755894223863516586942357732152353769140949310521935986778111260720589049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1592816943556969653160323728977592807946007800617755894223863516586942357732152353769140949310521935986778111260720589049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140730044159298199903435917439077028856487533533448443439821878067524912775593584867470848877669189752678649 : Int) * 1592816943556969653160323728977592807946007800617755894223863516586942357732152353769140949310521935986778111260720589049 = (140730044159298199903435917439077028856487533533448443439821878067524912775593584867470848877669189752678649 : Int) * 1592816943556969653160323728977592807946007800617755894223863516586942357732152353769140949310521935986778111260720589049 := rfl
  have hBridge19 : (q11EdgeS001G026082P02LogP4 * (q11EdgeS001G026082P02LogY ^ 2)) = q11EdgeS001G026082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P02LogY ^ 2) 4 q11EdgeS001G026082P02LogP4 q11EdgeS001G026082P02LogP5 q11EdgeS001G026082P02LogP4_exact hBridge19
theorem q11EdgeS001G026082P02LogP6_exact : (q11EdgeS001G026082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P02LogP6 := by
  have hBridge1 : q11EdgeS001G026082P02LogP6 = N3.frac (378498522671004317879042234458779362868938915393166719113923638059673241868283335083771061841593298186303103828481174792301002321) (1748231898647496569296902925001399367556213288468009773504112528514063066665315208929146023912120392618903351781761986462852466401374233810255441) := rfl
  have hBridge2 : q11EdgeS001G026082P02LogP5 = N3.frac (140730044159298199903435917439077028856487533533448443439821878067524912775593584867470848877669189752678649) (1592816943556969653160323728977592807946007800617755894223863516586942357732152353769140949310521935986778111260720589049) := rfl
  have hBridge3 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hInt4 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge8 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge10 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge9.trans hBridge8
  have hInt11 : (1592816943556969653160323728977592807946007800617755894223863516586942357732152353769140949310521935986778111260720589049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1748231898647496569296902925001399367556213288468009773504112528514063066665315208929146023912120392618903351781761986462852466401374233810255441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140730044159298199903435917439077028856487533533448443439821878067524912775593584867470848877669189752678649 : Int) * (2689536018638394453529 : Int) * (1748231898647496569296902925001399367556213288468009773504112528514063066665315208929146023912120392618903351781761986462852466401374233810255441 : Int) = (378498522671004317879042234458779362868938915393166719113923638059673241868283335083771061841593298186303103828481174792301002321 : Int) * 1592816943556969653160323728977592807946007800617755894223863516586942357732152353769140949310521935986778111260720589049 * 1097572389419379786346009 := rfl
  have hBridge15 : (q11EdgeS001G026082P02LogP5 * (q11EdgeS001G026082P02LogY ^ 2)) = N3.frac (378498522671004317879042234458779362868938915393166719113923638059673241868283335083771061841593298186303103828481174792301002321) (1748231898647496569296902925001399367556213288468009773504112528514063066665315208929146023912120392618903351781761986462852466401374233810255441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1748231898647496569296902925001399367556213288468009773504112528514063066665315208929146023912120392618903351781761986462852466401374233810255441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1748231898647496569296902925001399367556213288468009773504112528514063066665315208929146023912120392618903351781761986462852466401374233810255441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (378498522671004317879042234458779362868938915393166719113923638059673241868283335083771061841593298186303103828481174792301002321 : Int) * 1748231898647496569296902925001399367556213288468009773504112528514063066665315208929146023912120392618903351781761986462852466401374233810255441 = (378498522671004317879042234458779362868938915393166719113923638059673241868283335083771061841593298186303103828481174792301002321 : Int) * 1748231898647496569296902925001399367556213288468009773504112528514063066665315208929146023912120392618903351781761986462852466401374233810255441 := rfl
  have hBridge19 : (q11EdgeS001G026082P02LogP5 * (q11EdgeS001G026082P02LogY ^ 2)) = q11EdgeS001G026082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P02LogY ^ 2) 5 q11EdgeS001G026082P02LogP5 q11EdgeS001G026082P02LogP6 q11EdgeS001G026082P02LogP5_exact hBridge19
def q11EdgeS001G026082P02LogPositive : QI := ⟨((707650918703 : Rat) / 549755813888), ((44228182419 : Rat) / 34359738368)⟩
theorem q11EdgeS001G026082P02LogPositive_exact : logPos q11EdgeS001G026082P02LogArgument q11EdgeS001G026082P02LogK = q11EdgeS001G026082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082P02LogArgument q11EdgeS001G026082P02LogK q11EdgeS001G026082P02LogDown q11EdgeS001G026082P02LogUp q11EdgeS001G026082P02LogY q11EdgeS001G026082P02LogH0 q11EdgeS001G026082P02LogP6 q11EdgeS001G026082P02LogPositive
    q11EdgeS001G026082P02LogDown_exact q11EdgeS001G026082P02LogUp_exact q11EdgeS001G026082P02LogY_exact q11EdgeS001G026082P02LogH0_exact q11EdgeS001G026082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P02LogDown = N3.frac (497895077115) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G026082P02LogUp = N3.frac (995790154231) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082P02LogY = N3.frac (-51860736773) (1047650891003) := rfl
  have hBridge7 : q11EdgeS001G026082P02LogH0 = N3.frac (5523625433568083866094723231098626315136126977068536768706966077788701472601139734044061232600366040380951767094446733171212) (5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785) := rfl
  have hBridge8 : q11EdgeS001G026082P02LogP6 = N3.frac (378498522671004317879042234458779362868938915393166719113923638059673241868283335083771061841593298186303103828481174792301002321) (1748231898647496569296902925001399367556213288468009773504112528514063066665315208929146023912120392618903351781761986462852466401374233810255441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (497895077115 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497895077114 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1047650891003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047650891002 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51860736773 : Int) * 1 < (0 : Int) * 1047650891003 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51860736772 rfl
  have hBridge16 : q11EdgeS001G026082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G026082P02LogY) = N3.frac (51860736773) (1047650891003) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51860736773) (1047650891003))
  have hInt18 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51860736773 : Int) * (5523625433568083866094723231098626315136126977068536768706966077788701472601139734044061232600366040380951767094446733171212 : Int) * (5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355 : Int) = (-286459284642922395553526620972293906931165626820455592542183951331640088984045179367050286367781509523644828236494305059061993073378876 : Int) * 1047650891003 * 5519110709424899848200521720907359079532917029140524173485687084973755269541907905810073389360958508194186155518396841054785 := rfl
  have hBridge22 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogH0) = N3.frac (-286459284642922395553526620972293906931165626820455592542183951331640088984045179367050286367781509523644828236494305059061993073378876) (5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-286459284642922395553526620972293906931165626820455592542183951331640088984045179367050286367781509523644828236494305059061993073378876 : Int) * (5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355 : Int) = (-572918569285844791107053241944587813862331253640911185084367902663280177968090358734100572735563019047289656472988610118123986146757752 : Int) * 1 * 5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogH0)) = N3.frac (-572918569285844791107053241944587813862331253640911185084367902663280177968090358734100572735563019047289656472988610118123986146757752) (5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1748231898647496569296902925001399367556213288468009773504112528514063066665315208929146023912120392618903351781761986462852466401374233810255441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1831536706297916171439286082626112932442107542352219104073695711982533415407652066630466933447427673098200281114906092723082610786335837074960560402678697323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51860736773 : Int) * (378498522671004317879042234458779362868938915393166719113923638059673241868283335083771061841593298186303103828481174792301002321 : Int) * (1831536706297916171439286082626112932442107542352219104073695711982533415407652066630466933447427673098200281114906092723082610786335837074960560402678697323 : Int) = (19629212253210327809071426974616506656630691189021137022871221592635238462922604778162006942361574660160763581641750746289325228353443050133 : Int) * 1047650891003 * 1748231898647496569296902925001399367556213288468009773504112528514063066665315208929146023912120392618903351781761986462852466401374233810255441 := rfl
  have hBridge32 : ((-q11EdgeS001G026082P02LogY) * q11EdgeS001G026082P02LogP6) = N3.frac (19629212253210327809071426974616506656630691189021137022871221592635238462922604778162006942361574660160763581641750746289325228353443050133) (1831536706297916171439286082626112932442107542352219104073695711982533415407652066630466933447427673098200281114906092723082610786335837074960560402678697323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1047650891003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51860736773 : Int) * (-51860736773 : Int) * (1097572389419379786346009 : Int) = (2689536018638394453529 : Int) * 1047650891003 * 1047650891003 := rfl
  have hBridge37 : (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) = N3.frac (2689536018638394453529) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G026082P02LogY ^ 2) = (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogY) := pow_two q11EdgeS001G026082P02LogY
  have hBridge39 : (q11EdgeS001G026082P02LogY ^ 2) = N3.frac (2689536018638394453529) (1097572389419379786346009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1097572389419379786346009 - (2689536018638394453529 : Int) * 1) * (1097572389419379786346009 : Int) = (1094882853400741391892480 : Int) * 1 * 1097572389419379786346009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G026082P02LogY ^ 2)) = N3.frac (1094882853400741391892480) (1097572389419379786346009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1831536706297916171439286082626112932442107542352219104073695711982533415407652066630466933447427673098200281114906092723082610786335837074960560402678697323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1097572389419379786346009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1827048634268651257808676004427545176260618662168284048669305633830722018357125123551274918126363611068061969524472710336220540745808622143822675388724674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1094882853400741391892480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (19629212253210327809071426974616506656630691189021137022871221592635238462922604778162006942361574660160763581641750746289325228353443050133 : Int) * 1097572389419379786346009 * (1827048634268651257808676004427545176260618662168284048669305633830722018357125123551274918126363611068061969524472710336220540745808622143822675388724674560 : Int) = (19629212253210327809071426974616506656630691189021137022871221592635238462922604778162006942361574660160763581641750746289325228353443050133 : Int) * 1831536706297916171439286082626112932442107542352219104073695711982533415407652066630466933447427673098200281114906092723082610786335837074960560402678697323 * (1094882853400741391892480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G026082P02LogY) * q11EdgeS001G026082P02LogP6) / ((1 : Rat) - (q11EdgeS001G026082P02LogY ^ 2))) = N3.frac (19629212253210327809071426974616506656630691189021137022871221592635238462922604778162006942361574660160763581641750746289325228353443050133) (1827048634268651257808676004427545176260618662168284048669305633830722018357125123551274918126363611068061969524472710336220540745808622143822675388724674560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1827048634268651257808676004427545176260618662168284048669305633830722018357125123551274918126363611068061969524472710336220540745808622143822675388724674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (913524317134325628904338002213772588130309331084142024334652816915361009178562561775637459063181805534030984762236355168110270372904311071911337694362337280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (19629212253210327809071426974616506656630691189021137022871221592635238462922604778162006942361574660160763581641750746289325228353443050133 : Int) * (913524317134325628904338002213772588130309331084142024334652816915361009178562561775637459063181805534030984762236355168110270372904311071911337694362337280 : Int) = (19629212253210327809071426974616506656630691189021137022871221592635238462922604778162006942361574660160763581641750746289325228353443050133 : Int) * 1 * 1827048634268651257808676004427545176260618662168284048669305633830722018357125123551274918126363611068061969524472710336220540745808622143822675388724674560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G026082P02LogY) * q11EdgeS001G026082P02LogP6) / ((1 : Rat) - (q11EdgeS001G026082P02LogY ^ 2)))) = N3.frac (19629212253210327809071426974616506656630691189021137022871221592635238462922604778162006942361574660160763581641750746289325228353443050133) (913524317134325628904338002213772588130309331084142024334652816915361009178562561775637459063181805534030984762236355168110270372904311071911337694362337280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G026082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G026082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G026082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G026082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((995790154231 : Int) * 549755813888 - (497895077115 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G026082P02LogUp - q11EdgeS001G026082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (995790154230 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (497895077115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (995790154230 : Int) = (1 : Int) * 1099511627776 * (497895077115 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G026082P02LogUp - q11EdgeS001G026082P02LogDown) / q11EdgeS001G026082P02LogDown) = N3.frac (1) (995790154230) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (913524317134325628904338002213772588130309331084142024334652816915361009178562561775637459063181805534030984762236355168110270372904311071911337694362337280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14068274483868614685126805234092097857206763698695787174753653380496559541349863451344816869572999805224077165338439869588898163742726390507434600493179994112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-572918569285844791107053241944587813862331253640911185084367902663280177968090358734100572735563019047289656472988610118123986146757752 : Int) * 913524317134325628904338002213772588130309331084142024334652816915361009178562561775637459063181805534030984762236355168110270372904311071911337694362337280 - (19629212253210327809071426974616506656630691189021137022871221592635238462922604778162006942361574660160763581641750746289325228353443050133 : Int) * 5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355) * (14068274483868614685126805234092097857206763698695787174753653380496559541349863451344816869572999805224077165338439869588898163742726390507434600493179994112 : Int) = (-1393952706457680529621284621389637768157261486954142327773688166563747840494996268456383174944560247852120511418786037224334577538519625048422256271403839837 : Int) * 5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355 * 913524317134325628904338002213772588130309331084142024334652816915361009178562561775637459063181805534030984762236355168110270372904311071911337694362337280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P02LogY) * q11EdgeS001G026082P02LogP6) / ((1 : Rat) - (q11EdgeS001G026082P02LogY ^ 2))))) = N3.frac (-1393952706457680529621284621389637768157261486954142327773688166563747840494996268456383174944560247852120511418786037224334577538519625048422256271403839837) (14068274483868614685126805234092097857206763698695787174753653380496559541349863451344816869572999805224077165338439869588898163742726390507434600493179994112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G026082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14068274483868614685126805234092097857206763698695787174753653380496559541349863451344816869572999805224077165338439869588898163742726390507434600493179994112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6708276025709445326388743035360382965663320397708791339279963197944907923388416028664024767672061827289618094128818449778031427260745234731404590841856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1393952706457680529621284621389637768157261486954142327773688166563747840494996268456383174944560247852120511418786037224334577538519625048422256271403839837 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14068274483868614685126805234092097857206763698695787174753653380496559541349863451344816869572999805224077165338439869588898163742726390507434600493179994112) * (6708276025709445326388743035360382965663320397708791339279963197944907923388416028664024767672061827289618094128818449778031427260745234731404590841856000000000000000000000 : Int) = (8634956780059919169926345925105893698322939913681571366105302678135488527712409187261246041681905271528065498497406906086599553143686238720531457659177247280783516656225279 : Int) * 14068274483868614685126805234092097857206763698695787174753653380496559541349863451344816869572999805224077165338439869588898163742726390507434600493179994112 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P02LogY) * q11EdgeS001G026082P02LogP6) / ((1 : Rat) - (q11EdgeS001G026082P02LogY ^ 2))))) + ((q11EdgeS001G026082P02LogK : Rat) * L2.lo)) = N3.frac (8634956780059919169926345925105893698322939913681571366105302678135488527712409187261246041681905271528065498497406906086599553143686238720531457659177247280783516656225279) (6708276025709445326388743035360382965663320397708791339279963197944907923388416028664024767672061827289618094128818449778031427260745234731404590841856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (913524317134325628904338002213772588130309331084142024334652816915361009178562561775637459063181805534030984762236355168110270372904311071911337694362337280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23447124139781024475211342056820163095344606164492978624589422300827599235583105752241361449288333008706795275564066449314830272904543984179057667488633323520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-572918569285844791107053241944587813862331253640911185084367902663280177968090358734100572735563019047289656472988610118123986146757752 : Int) * 913524317134325628904338002213772588130309331084142024334652816915361009178562561775637459063181805534030984762236355168110270372904311071911337694362337280 + (19629212253210327809071426974616506656630691189021137022871221592635238462922604778162006942361574660160763581641750746289325228353443050133 : Int) * 5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355) * (23447124139781024475211342056820163095344606164492978624589422300827599235583105752241361449288333008706795275564066449314830272904543984179057667488633323520 : Int) = (-2323254510762799875069245370852568747928851114609562172580665907854545893435618692151730861547221800770511144470477507121360438287661065562008704975596492901 : Int) * 5782101252273195755681316027118049633292322466646741865646740222840404481006446245170493186856828321891752802373295575889186075586599355 * 913524317134325628904338002213772588130309331084142024334652816915361009178562561775637459063181805534030984762236355168110270372904311071911337694362337280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P02LogY) * q11EdgeS001G026082P02LogP6) / ((1 : Rat) - (q11EdgeS001G026082P02LogY ^ 2))))) = N3.frac (-2323254510762799875069245370852568747928851114609562172580665907854545893435618692151730861547221800770511144470477507121360438287661065562008704975596492901) (23447124139781024475211342056820163095344606164492978624589422300827599235583105752241361449288333008706795275564066449314830272904543984179057667488633323520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23447124139781024475211342056820163095344606164492978624589422300827599235583105752241361449288333008706795275564066449314830272904543984179057667488633323520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (995790154230 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (70341372419343073425634026170460489286033818493478935873768266902482797706749317256724084347864999026120385826692199347944490818713631952537173002465899970560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2323254510762799875069245370852568747928851114609562172580665907854545893435618692151730861547221800770511144470477507121360438287661065562008704975596492901 : Int) * 995790154230 + (1 : Int) * 23447124139781024475211342056820163095344606164492978624589422300827599235583105752241361449288333008706795275564066449314830272904543984179057667488633323520) * (70341372419343073425634026170460489286033818493478935873768266902482797706749317256724084347864999026120385826692199347944490818713631952537173002465899970560 : Int) = (-6969763532217760874542707784940121152843370631490779835993706005596258408780150897508818782577482600727914888552946081148444960922544326457537501250473904431 : Int) * 23447124139781024475211342056820163095344606164492978624589422300827599235583105752241361449288333008706795275564066449314830272904543984179057667488633323520 * 995790154230 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P02LogY) * q11EdgeS001G026082P02LogP6) / ((1 : Rat) - (q11EdgeS001G026082P02LogY ^ 2))))) + ((q11EdgeS001G026082P02LogUp - q11EdgeS001G026082P02LogDown) / q11EdgeS001G026082P02LogDown)) = N3.frac (-6969763532217760874542707784940121152843370631490779835993706005596258408780150897508818782577482600727914888552946081148444960922544326457537501250473904431) (70341372419343073425634026170460489286033818493478935873768266902482797706749317256724084347864999026120385826692199347944490818713631952537173002465899970560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G026082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (70341372419343073425634026170460489286033818493478935873768266902482797706749317256724084347864999026120385826692199347944490818713631952537173002465899970560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6708276025709445326388743035360382965663320397708791339279963197944907923388416028664024767672061827289618094128818449778031427260745234731404590841856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6969763532217760874542707784940121152843370631490779835993706005596258408780150897508818782577482600727914888552946081148444960922544326457537501250473904431 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 70341372419343073425634026170460489286033818493478935873768266902482797706749317256724084347864999026120385826692199347944490818713631952537173002465899970560) * (6708276025709445326388743035360382965663320397708791339279963197944907923388416028664024767672061827289618094128818449778031427260745234731404590841856000000000000000000000 : Int) = (8634956780066656094451072608421814893810363319864895491533197505425969967821887849616484258802916745474268333316887239703377802733934174729028959198786446676828662263690241 : Int) * 70341372419343073425634026170460489286033818493478935873768266902482797706749317256724084347864999026120385826692199347944490818713631952537173002465899970560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P02LogY) * q11EdgeS001G026082P02LogP6) / ((1 : Rat) - (q11EdgeS001G026082P02LogY ^ 2))))) + ((q11EdgeS001G026082P02LogUp - q11EdgeS001G026082P02LogDown) / q11EdgeS001G026082P02LogDown)) + ((q11EdgeS001G026082P02LogK : Rat) * L2.hi)) = N3.frac (8634956780066656094451072608421814893810363319864895491533197505425969967821887849616484258802916745474268333316887239703377802733934174729028959198786446676828662263690241) (6708276025709445326388743035360382965663320397708791339279963197944907923388416028664024767672061827289618094128818449778031427260745234731404590841856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6708276025709445326388743035360382965663320397708791339279963197944907923388416028664024767672061827289618094128818449778031427260745234731404590841856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1415301837406 : Int) * 6708276025709445326388743035360382965663320397708791339279963197944907923388416028664024767672061827289618094128818449778031427260745234731404590841856000000000000000000000 ≤ (8634956780059919169926345925105893698322939913681571366105302678135488527712409187261246041681905271528065498497406906086599553143686238720531457659177247280783516656225279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5892080213615957560510124731155579357734410677561925970435328644931624296054021514347036487428241592688136599660624841943306180406778252993560611331618123355865117049749504 rfl
  have hInt115 : (8634956780059919169926345925105893698322939913681571366105302678135488527712409187261246041681905271528065498497406906086599553143686238720531457659177247280783516656225279 : Int) * 1099511627776 < ((1415301837406 : Int)+1) * 6708276025709445326388743035360382965663320397708791339279963197944907923388416028664024767672061827289618094128818449778031427260745234731404590841856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816195812093487765878618304204803607928909720146865368844634553013283627334394514316988280243820234601481494468193607834725246853966981737843979510237876644134882950250495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P02LogY) * q11EdgeS001G026082P02LogP6) / ((1 : Rat) - (q11EdgeS001G026082P02LogY ^ 2))))) + ((q11EdgeS001G026082P02LogK : Rat) * L2.lo))) = N3.frac (1415301837406) 1099511627776 := root129_rdn_cert (1415301837406 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6708276025709445326388743035360382965663320397708791339279963197944907923388416028664024767672061827289618094128818449778031427260745234731404590841856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1415301837408 : Int)-1) * 6708276025709445326388743035360382965663320397708791339279963197944907923388416028664024767672061827289618094128818449778031427260745234731404590841856000000000000000000000 < (8634956780066656094451072608421814893810363319864895491533197505425969967821887849616484258802916745474268333316887239703377802733934174729028959198786446676828662263690241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6591131038292802968311556603112011460820222895689368702243001252476256065612671552650449809918672932030991234935192983970787889273405104106932987339516267002601822555734015 rfl
  have hInt119 : (8634956780066656094451072608421814893810363319864895491533197505425969967821887849616484258802916745474268333316887239703377802733934174729028959198786446676828662263690241 : Int) * 1099511627776 ≤ (1415301837408 : Int) * 6708276025709445326388743035360382965663320397708791339279963197944907923388416028664024767672061827289618094128818449778031427260745234731404590841856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117144987416642358077186432248371504843097502019422637036961945468651857775744476013574957753388895258626859193625465807243537987340130624471603502339732997398177444265984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P02LogY) * q11EdgeS001G026082P02LogP6) / ((1 : Rat) - (q11EdgeS001G026082P02LogY ^ 2))))) + ((q11EdgeS001G026082P02LogUp - q11EdgeS001G026082P02LogDown) / q11EdgeS001G026082P02LogDown)) + ((q11EdgeS001G026082P02LogK : Rat) * L2.hi))) = N3.frac (1415301837408) 1099511627776 := root129_rup_cert (1415301837408 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G026082P02LogPositive.lo = N3.frac (707650918703) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G026082P02LogPositive.hi = N3.frac (44228182419) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1415301837406 : Int) * 549755813888 = (707650918703 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P02LogY) * q11EdgeS001G026082P02LogP6) / ((1 : Rat) - (q11EdgeS001G026082P02LogY ^ 2))))) + ((q11EdgeS001G026082P02LogK : Rat) * L2.lo))) = q11EdgeS001G026082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1415301837408 : Int) * 34359738368 = (44228182419 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G026082P02LogY * q11EdgeS001G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P02LogY) * q11EdgeS001G026082P02LogP6) / ((1 : Rat) - (q11EdgeS001G026082P02LogY ^ 2))))) + ((q11EdgeS001G026082P02LogUp - q11EdgeS001G026082P02LogDown) / q11EdgeS001G026082P02LogDown)) + ((q11EdgeS001G026082P02LogK : Rat) * L2.hi))) = q11EdgeS001G026082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G026082P02LogValue : QI := ⟨((707650918703 : Rat) / 549755813888), ((44228182419 : Rat) / 34359738368)⟩
theorem q11EdgeS001G026082P02LogValue_exact : logI q11EdgeS001G026082P02LogArgument = q11EdgeS001G026082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082P02LogArgument q11EdgeS001G026082P02LogK q11EdgeS001G026082P02LogPositive q11EdgeS001G026082P02LogValue q11EdgeS001G026082P02LogK_exact q11EdgeS001G026082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P02LogArgument = N3.frac (91039237658196192034152731894356114825872361) (25130470502197057979084271764086584025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt7 : (0 : Int) * 25130470502197057979084271764086584025000000 < (91039237658196192034152731894356114825872361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91039237658196192034152731894356114825872360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P02LogPositive.lo = N3.frac (707650918703) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G026082P02LogPositive.hi = N3.frac (44228182419) (34359738368) := rfl
  have hBridge11 : q11EdgeS001G026082P02LogValue.lo = N3.frac (707650918703) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G026082P02LogValue.hi = N3.frac (44228182419) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (707650918703 : Int) * 549755813888 = (707650918703 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G026082P02LogPositive.lo = q11EdgeS001G026082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44228182419 : Int) * 34359738368 = (44228182419 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS001G026082P02LogPositive.hi = q11EdgeS001G026082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082P02AtanMagnitude : Rat := ((9523527847223166055981 : Rat) / 584512618650000000000)
def q11EdgeS001G026082P02AtanReduced : Rat := ((584512618650000000000 : Rat) / 9523527847223166055981)
def q11EdgeS001G026082P02AtanRatio : Rat := ((584512618650000000000 : Rat) / 9523527847223166055981)
def q11EdgeS001G026082P02AtanDown : Rat := ((67483230069 : Rat) / 1099511627776)
def q11EdgeS001G026082P02AtanUp : Rat := ((33741615035 : Rat) / 549755813888)
def q11EdgeS001G026082P02AtanIndex : Nat := 0
theorem q11EdgeS001G026082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082P02AtanArgument = q11EdgeS001G026082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082P02AtanArgument = N3.frac (9523527847223166055981) (584512618650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (0 : Int) * 584512618650000000000 ≤ (9523527847223166055981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9523527847223166055981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082P02AtanMagnitude = N3.frac (9523527847223166055981) (584512618650000000000) := rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9523527847223166055981 : Int) * 584512618650000000000 = (9523527847223166055981 : Int) * 584512618650000000000 := rfl
  have hBridge11 : q11EdgeS001G026082P02AtanArgument = q11EdgeS001G026082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082P02AtanMagnitude = q11EdgeS001G026082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G026082P02AtanMagnitude = N3.frac (9523527847223166055981) (584512618650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (1 : Int) * 584512618650000000000 < (9523527847223166055981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8939015228573166055980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9523527847223166055981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9523527847223166055981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 584512618650000000000 * (9523527847223166055981 : Int) = (584512618650000000000 : Int) * 1 * (9523527847223166055981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082P02AtanMagnitude) = N3.frac (584512618650000000000) (9523527847223166055981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082P02AtanReduced = N3.frac (584512618650000000000) (9523527847223166055981) := rfl
  have hInt14 : (9523527847223166055981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9523527847223166055981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (584512618650000000000 : Int) * 9523527847223166055981 = (584512618650000000000 : Int) * 9523527847223166055981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082P02AtanMagnitude) = q11EdgeS001G026082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082P02AtanIndex_exact : atIdx q11EdgeS001G026082P02AtanReduced = q11EdgeS001G026082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G026082P02AtanReduced = N3.frac (584512618650000000000) (9523527847223166055981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9523527847223166055981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9523527847223166055980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (584512618650000000000 : Int) * 8 < (1 : Int) * 9523527847223166055981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4847426898023166055980 rfl
  have hBridge13 : q11EdgeS001G026082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082P02AtanIndex]
theorem q11EdgeS001G026082P02AtanRatio_exact : (q11EdgeS001G026082P02AtanReduced - (q11EdgeS001G026082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082P02AtanReduced * ((q11EdgeS001G026082P02AtanIndex : Rat) / 4)) = q11EdgeS001G026082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G026082P02AtanReduced = N3.frac (584512618650000000000) (9523527847223166055981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9523527847223166055981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9523527847223166055981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((584512618650000000000 : Int) * 1 - (0 : Int) * 9523527847223166055981) * (9523527847223166055981 : Int) = (584512618650000000000 : Int) * 9523527847223166055981 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082P02AtanReduced - ((q11EdgeS001G026082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (584512618650000000000) (9523527847223166055981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9523527847223166055981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (584512618650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9523527847223166055981 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082P02AtanReduced * ((q11EdgeS001G026082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082P02AtanReduced * ((q11EdgeS001G026082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9523527847223166055981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9523527847223166055981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (584512618650000000000 : Int) * 1 * (9523527847223166055981 : Int) = (584512618650000000000 : Int) * 9523527847223166055981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P02AtanReduced - ((q11EdgeS001G026082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P02AtanReduced * ((q11EdgeS001G026082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (584512618650000000000) (9523527847223166055981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082P02AtanRatio = N3.frac (584512618650000000000) (9523527847223166055981) := rfl
  have hInt35 : (9523527847223166055981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9523527847223166055981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (584512618650000000000 : Int) * 9523527847223166055981 = (584512618650000000000 : Int) * 9523527847223166055981 := rfl
  have hBridge38 : ((q11EdgeS001G026082P02AtanReduced - ((q11EdgeS001G026082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P02AtanReduced * ((q11EdgeS001G026082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082P02AtanDown_exact : rdn q11EdgeS001G026082P02AtanRatio = q11EdgeS001G026082P02AtanDown := by
  have hBridge1 : q11EdgeS001G026082P02AtanRatio = N3.frac (584512618650000000000) (9523527847223166055981) := rfl
  have hInt2 : 0 < (9523527847223166055981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67483230069 : Int) * 9523527847223166055981 ≤ (584512618650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4784637880042843507311 rfl
  have hInt4 : (584512618650000000000 : Int) * 1099511627776 < ((67483230069 : Int)+1) * 9523527847223166055981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4738889967180322548669 rfl
  have hBridge5 : (rdn q11EdgeS001G026082P02AtanRatio) = N3.frac (67483230069) 1099511627776 := root129_rdn_cert (67483230069 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67483230069 : Int) * 1099511627776 = (67483230069 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082P02AtanRatio) = q11EdgeS001G026082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082P02AtanUp_exact : rup q11EdgeS001G026082P02AtanRatio = q11EdgeS001G026082P02AtanUp := by
  have hBridge1 : q11EdgeS001G026082P02AtanRatio = N3.frac (584512618650000000000) (9523527847223166055981) := rfl
  have hInt2 : 0 < (9523527847223166055981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67483230070 : Int)-1) * 9523527847223166055981 < (584512618650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4784637880042843507310 rfl
  have hInt4 : (584512618650000000000 : Int) * 1099511627776 ≤ (67483230070 : Int) * 9523527847223166055981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4738889967180322548670 rfl
  have hBridge5 : (rup q11EdgeS001G026082P02AtanRatio) = N3.frac (67483230070) 1099511627776 := root129_rup_cert (67483230070 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P02AtanUp = N3.frac (33741615035) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67483230070 : Int) * 549755813888 = (33741615035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082P02AtanRatio) = q11EdgeS001G026082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082P02AtanH0 : Rat := ((992920685789894850789952385099328521161315737293832563062482062632572885961869602543709272440935567573902897934202368060757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G026082P02AtanH1 : Rat := ((820501323736341039824333415123837033723351402755310061833913845072318046784365706870578076964218569 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G026082P02AtanH2 : Rat := ((135682231975196118177265278079877600087502750138308501205608192570572459877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G026082P02AtanH3 : Rat := ((16029561155677410325392772190349152272025465215575 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G026082P02AtanH4 : Rat := ((13257198138696010650065087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G026082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P02AtanP1 : Rat := ((4553986340545585744761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G026082P02AtanP2 : Rat := ((20738791589875775658178304934366415038947121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G026082P02AtanP3 : Rat := ((94444173619715953699254048285399016100284618789016735832081783081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G026082P02AtanP4 : Rat := ((430097476608302202629125321873688453714069901358419970616767643659556648199308234188641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G026082P02AtanP5 : Rat := ((1958658033577332813460116135458048494634056755581069293849008589446773497736321569387480549678749502551459801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G026082P02AtanP6 : Rat := ((8919701930711050868112541883809143434754490311517485093930272172880634373320033352568896541287573537187025287457814805256337852561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G026082P02AtanH6_exact : hsum (-q11EdgeS001G026082P02AtanDown ^ 2) 6 0 = q11EdgeS001G026082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge8 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (-4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082P02AtanH5_exact : hsum (-q11EdgeS001G026082P02AtanDown ^ 2) 5 1 = q11EdgeS001G026082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge8 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (-4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4553986340545585744761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH6)) = q11EdgeS001G026082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P02AtanDown ^ 2) 5 0 q11EdgeS001G026082P02AtanH6 q11EdgeS001G026082P02AtanH5 q11EdgeS001G026082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_929d8d90e8fc4fa8 : q11EdgeS001G026082P02AtanH4 = N3.frac (13257198138696010650065087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanH4_exact : hsum (-q11EdgeS001G026082P02AtanDown ^ 2) 4 2 = q11EdgeS001G026082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge8 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (-4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P02AtanH4 = N3.frac (13257198138696010650065087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_929d8d90e8fc4fa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4553986340545585744761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4553986340545585744761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH5) = N3.frac (-4553986340545585744761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4553986340545585744761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257198138696010650065087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH5)) = N3.frac (13257198138696010650065087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257198138696010650065087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257198138696010650065087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH5)) = q11EdgeS001G026082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P02AtanDown ^ 2) 4 1 q11EdgeS001G026082P02AtanH5 q11EdgeS001G026082P02AtanH4 q11EdgeS001G026082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6406a7d75a6ae9b7 : q11EdgeS001G026082P02AtanH3 = N3.frac (16029561155677410325392772190349152272025465215575) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanH3_exact : hsum (-q11EdgeS001G026082P02AtanDown ^ 2) 3 3 = q11EdgeS001G026082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge8 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (-4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P02AtanH3 = N3.frac (16029561155677410325392772190349152272025465215575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6406a7d75a6ae9b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P02AtanH4 = N3.frac (13257198138696010650065087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_929d8d90e8fc4fa8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4553986340545585744761 : Int) * (13257198138696010650065087 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6708122137503110692537281361422992027113251023 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH4) = N3.frac (-6708122137503110692537281361422992027113251023) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6708122137503110692537281361422992027113251023 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16029561155677410325392772190349152272025465215575 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH4)) = N3.frac (16029561155677410325392772190349152272025465215575) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16029561155677410325392772190349152272025465215575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16029561155677410325392772190349152272025465215575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH4)) = q11EdgeS001G026082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P02AtanDown ^ 2) 3 2 q11EdgeS001G026082P02AtanH4 q11EdgeS001G026082P02AtanH3 q11EdgeS001G026082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c25f2e1a9fa036a5 : q11EdgeS001G026082P02AtanH2 = N3.frac (135682231975196118177265278079877600087502750138308501205608192570572459877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanH2_exact : hsum (-q11EdgeS001G026082P02AtanDown ^ 2) 2 4 = q11EdgeS001G026082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge8 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (-4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P02AtanH2 = N3.frac (135682231975196118177265278079877600087502750138308501205608192570572459877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c25f2e1a9fa036a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P02AtanH3 = N3.frac (16029561155677410325392772190349152272025465215575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6406a7d75a6ae9b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4553986340545585744761 : Int) * (16029561155677410325392772190349152272025465215575 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-72998402547895040129725895465425126242701984222831713951096985791852575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH3) = N3.frac (-72998402547895040129725895465425126242701984222831713951096985791852575) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-72998402547895040129725895465425126242701984222831713951096985791852575 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135682231975196118177265278079877600087502750138308501205608192570572459877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH3)) = N3.frac (135682231975196118177265278079877600087502750138308501205608192570572459877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135682231975196118177265278079877600087502750138308501205608192570572459877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135682231975196118177265278079877600087502750138308501205608192570572459877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH3)) = q11EdgeS001G026082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P02AtanDown ^ 2) 2 3 q11EdgeS001G026082P02AtanH3 q11EdgeS001G026082P02AtanH2 q11EdgeS001G026082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d395151dcfb43b91 : q11EdgeS001G026082P02AtanH1 = N3.frac (820501323736341039824333415123837033723351402755310061833913845072318046784365706870578076964218569) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanH1_exact : hsum (-q11EdgeS001G026082P02AtanDown ^ 2) 1 5 = q11EdgeS001G026082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge8 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (-4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P02AtanH1 = N3.frac (820501323736341039824333415123837033723351402755310061833913845072318046784365706870578076964218569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d395151dcfb43b91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P02AtanH2 = N3.frac (135682231975196118177265278079877600087502750138308501205608192570572459877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c25f2e1a9fa036a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4553986340545585744761 : Int) * (135682231975196118177265278079877600087502750138308501205608192570572459877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-617895031069780632583313917146843466229946117333751531899057979745515880393634962754108835454397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH2) = N3.frac (-617895031069780632583313917146843466229946117333751531899057979745515880393634962754108835454397) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-617895031069780632583313917146843466229946117333751531899057979745515880393634962754108835454397 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820501323736341039824333415123837033723351402755310061833913845072318046784365706870578076964218569 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH2)) = N3.frac (820501323736341039824333415123837033723351402755310061833913845072318046784365706870578076964218569) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820501323736341039824333415123837033723351402755310061833913845072318046784365706870578076964218569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820501323736341039824333415123837033723351402755310061833913845072318046784365706870578076964218569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH2)) = q11EdgeS001G026082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P02AtanDown ^ 2) 1 4 q11EdgeS001G026082P02AtanH2 q11EdgeS001G026082P02AtanH1 q11EdgeS001G026082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e70a8277f381627a : q11EdgeS001G026082P02AtanH0 = N3.frac (992920685789894850789952385099328521161315737293832563062482062632572885961869602543709272440935567573902897934202368060757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanH0_exact : hsum (-q11EdgeS001G026082P02AtanDown ^ 2) 0 6 = q11EdgeS001G026082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge8 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (-4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P02AtanH0 = N3.frac (992920685789894850789952385099328521161315737293832563062482062632572885961869602543709272440935567573902897934202368060757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e70a8277f381627a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P02AtanH1 = N3.frac (820501323736341039824333415123837033723351402755310061833913845072318046784365706870578076964218569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d395151dcfb43b91
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4553986340545585744761 : Int) * (820501323736341039824333415123837033723351402755310061833913845072318046784365706870578076964218569 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1245517273564956227576496121831050455620992945418489377321789635576448514614257388704188571917497528919823275305416889003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH1) = N3.frac (-1245517273564956227576496121831050455620992945418489377321789635576448514614257388704188571917497528919823275305416889003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1245517273564956227576496121831050455620992945418489377321789635576448514614257388704188571917497528919823275305416889003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992920685789894850789952385099328521161315737293832563062482062632572885961869602543709272440935567573902897934202368060757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH1)) = N3.frac (992920685789894850789952385099328521161315737293832563062482062632572885961869602543709272440935567573902897934202368060757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992920685789894850789952385099328521161315737293832563062482062632572885961869602543709272440935567573902897934202368060757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992920685789894850789952385099328521161315737293832563062482062632572885961869602543709272440935567573902897934202368060757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P02AtanDown ^ 2)) * q11EdgeS001G026082P02AtanH1)) = q11EdgeS001G026082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P02AtanDown ^ 2) 0 5 q11EdgeS001G026082P02AtanH1 q11EdgeS001G026082P02AtanH0 q11EdgeS001G026082P02AtanH1_exact hBridge33
theorem q11EdgeS001G026082P02AtanP0_exact : (q11EdgeS001G026082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G026082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0d3c32f5e28f1ea0 : q11EdgeS001G026082P02AtanP1 = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanP1_exact : (q11EdgeS001G026082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G026082P02AtanP1 = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d3c32f5e28f1ea0
  have hBridge2 : q11EdgeS001G026082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge10 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4553986340545585744761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P02AtanP0 * (q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4553986340545585744761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4553986340545585744761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P02AtanP0 * (q11EdgeS001G026082P02AtanDown ^ 2)) = q11EdgeS001G026082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P02AtanDown ^ 2) 0 q11EdgeS001G026082P02AtanP0 q11EdgeS001G026082P02AtanP1 q11EdgeS001G026082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_586bfe28b3d96c3b : q11EdgeS001G026082P02AtanP2 = N3.frac (20738791589875775658178304934366415038947121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanP2_exact : (q11EdgeS001G026082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G026082P02AtanP2 = N3.frac (20738791589875775658178304934366415038947121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_586bfe28b3d96c3b
  have hBridge2 : q11EdgeS001G026082P02AtanP1 = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d3c32f5e28f1ea0
  have hBridge3 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge10 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4553986340545585744761 : Int) * (4553986340545585744761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20738791589875775658178304934366415038947121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P02AtanP1 * (q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (20738791589875775658178304934366415038947121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20738791589875775658178304934366415038947121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20738791589875775658178304934366415038947121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P02AtanP1 * (q11EdgeS001G026082P02AtanDown ^ 2)) = q11EdgeS001G026082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P02AtanDown ^ 2) 1 q11EdgeS001G026082P02AtanP1 q11EdgeS001G026082P02AtanP2 q11EdgeS001G026082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cf742be2d0a45927 : q11EdgeS001G026082P02AtanP3 = N3.frac (94444173619715953699254048285399016100284618789016735832081783081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanP3_exact : (q11EdgeS001G026082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G026082P02AtanP3 = N3.frac (94444173619715953699254048285399016100284618789016735832081783081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf742be2d0a45927
  have hBridge2 : q11EdgeS001G026082P02AtanP2 = N3.frac (20738791589875775658178304934366415038947121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_586bfe28b3d96c3b
  have hBridge3 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge10 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20738791589875775658178304934366415038947121 : Int) * (4553986340545585744761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (94444173619715953699254048285399016100284618789016735832081783081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P02AtanP2 * (q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (94444173619715953699254048285399016100284618789016735832081783081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94444173619715953699254048285399016100284618789016735832081783081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (94444173619715953699254048285399016100284618789016735832081783081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P02AtanP2 * (q11EdgeS001G026082P02AtanDown ^ 2)) = q11EdgeS001G026082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P02AtanDown ^ 2) 2 q11EdgeS001G026082P02AtanP2 q11EdgeS001G026082P02AtanP3 q11EdgeS001G026082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_06aaa928306ff11e : q11EdgeS001G026082P02AtanP4 = N3.frac (430097476608302202629125321873688453714069901358419970616767643659556648199308234188641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanP4_exact : (q11EdgeS001G026082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G026082P02AtanP4 = N3.frac (430097476608302202629125321873688453714069901358419970616767643659556648199308234188641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06aaa928306ff11e
  have hBridge2 : q11EdgeS001G026082P02AtanP3 = N3.frac (94444173619715953699254048285399016100284618789016735832081783081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf742be2d0a45927
  have hBridge3 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge10 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94444173619715953699254048285399016100284618789016735832081783081 : Int) * (4553986340545585744761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (430097476608302202629125321873688453714069901358419970616767643659556648199308234188641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P02AtanP3 * (q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (430097476608302202629125321873688453714069901358419970616767643659556648199308234188641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (430097476608302202629125321873688453714069901358419970616767643659556648199308234188641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (430097476608302202629125321873688453714069901358419970616767643659556648199308234188641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P02AtanP3 * (q11EdgeS001G026082P02AtanDown ^ 2)) = q11EdgeS001G026082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P02AtanDown ^ 2) 3 q11EdgeS001G026082P02AtanP3 q11EdgeS001G026082P02AtanP4 q11EdgeS001G026082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fe21530642fb1af3 : q11EdgeS001G026082P02AtanP5 = N3.frac (1958658033577332813460116135458048494634056755581069293849008589446773497736321569387480549678749502551459801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanP5_exact : (q11EdgeS001G026082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G026082P02AtanP5 = N3.frac (1958658033577332813460116135458048494634056755581069293849008589446773497736321569387480549678749502551459801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe21530642fb1af3
  have hBridge2 : q11EdgeS001G026082P02AtanP4 = N3.frac (430097476608302202629125321873688453714069901358419970616767643659556648199308234188641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06aaa928306ff11e
  have hBridge3 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge10 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (430097476608302202629125321873688453714069901358419970616767643659556648199308234188641 : Int) * (4553986340545585744761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1958658033577332813460116135458048494634056755581069293849008589446773497736321569387480549678749502551459801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P02AtanP4 * (q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (1958658033577332813460116135458048494634056755581069293849008589446773497736321569387480549678749502551459801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1958658033577332813460116135458048494634056755581069293849008589446773497736321569387480549678749502551459801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1958658033577332813460116135458048494634056755581069293849008589446773497736321569387480549678749502551459801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P02AtanP4 * (q11EdgeS001G026082P02AtanDown ^ 2)) = q11EdgeS001G026082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P02AtanDown ^ 2) 4 q11EdgeS001G026082P02AtanP4 q11EdgeS001G026082P02AtanP5 q11EdgeS001G026082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6dccd151632fb06c : q11EdgeS001G026082P02AtanP6 = N3.frac (8919701930711050868112541883809143434754490311517485093930272172880634373320033352568896541287573537187025287457814805256337852561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanP6_exact : (q11EdgeS001G026082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G026082P02AtanP6 = N3.frac (8919701930711050868112541883809143434754490311517485093930272172880634373320033352568896541287573537187025287457814805256337852561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6dccd151632fb06c
  have hBridge2 : q11EdgeS001G026082P02AtanP5 = N3.frac (1958658033577332813460116135458048494634056755581069293849008589446773497736321569387480549678749502551459801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe21530642fb1af3
  have hBridge3 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67483230069 : Int) * (67483230069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4553986340545585744761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P02AtanDown ^ 2) = (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanDown) := pow_two q11EdgeS001G026082P02AtanDown
  have hBridge10 : (q11EdgeS001G026082P02AtanDown ^ 2) = N3.frac (4553986340545585744761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1958658033577332813460116135458048494634056755581069293849008589446773497736321569387480549678749502551459801 : Int) * (4553986340545585744761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8919701930711050868112541883809143434754490311517485093930272172880634373320033352568896541287573537187025287457814805256337852561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P02AtanP5 * (q11EdgeS001G026082P02AtanDown ^ 2)) = N3.frac (8919701930711050868112541883809143434754490311517485093930272172880634373320033352568896541287573537187025287457814805256337852561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8919701930711050868112541883809143434754490311517485093930272172880634373320033352568896541287573537187025287457814805256337852561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8919701930711050868112541883809143434754490311517485093930272172880634373320033352568896541287573537187025287457814805256337852561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P02AtanP5 * (q11EdgeS001G026082P02AtanDown ^ 2)) = q11EdgeS001G026082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P02AtanDown ^ 2) 5 q11EdgeS001G026082P02AtanP5 q11EdgeS001G026082P02AtanP6 q11EdgeS001G026082P02AtanP5_exact hBridge19
def q11EdgeS001G026082P02AtanSeries : QI := ⟨((1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139 : Rat) / (5005 * 2 ^ 520)), ((1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G026082P02AtanShifted : QI := ⟨((1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139 : Rat) / (5005 * 2 ^ 520)), ((1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G026082P02AtanPositive : QI := ⟨((494611637485809708003701757870718698104823115737506975188727087478367438594882739780420055912876382031323997779144402156627537445280430845473522531091006707889657406129937423 : Rat) / (95462799072265625 * 2 ^ 520)), ((494611637486107727700253203362318789433758212913427821864998628339246517730747764805425278059264603752618384758791979623315599498503881132100915334543967799932863287801701361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G026082P02AtanValue : QI := ⟨((829855070427 : Rat) / 549755813888), ((207463767607 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_c7a7cff1ddb60e4c : q11EdgeS001G026082P02AtanSeries.lo = N3.frac (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28134560f6b60416 : q11EdgeS001G026082P02AtanSeries.hi = N3.frac (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanSeries_exact : atser q11EdgeS001G026082P02AtanRatio = q11EdgeS001G026082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082P02AtanRatio q11EdgeS001G026082P02AtanDown q11EdgeS001G026082P02AtanUp q11EdgeS001G026082P02AtanH0 q11EdgeS001G026082P02AtanP6 q11EdgeS001G026082P02AtanSeries
    q11EdgeS001G026082P02AtanDown_exact q11EdgeS001G026082P02AtanUp_exact q11EdgeS001G026082P02AtanH0_exact q11EdgeS001G026082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P02AtanDown = N3.frac (67483230069) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082P02AtanUp = N3.frac (33741615035) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G026082P02AtanH0 = N3.frac (992920685789894850789952385099328521161315737293832563062482062632572885961869602543709272440935567573902897934202368060757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e70a8277f381627a
  have hBridge7 : q11EdgeS001G026082P02AtanP6 = N3.frac (8919701930711050868112541883809143434754490311517485093930272172880634373320033352568896541287573537187025287457814805256337852561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6dccd151632fb06c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67483230069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67483230069 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (67483230069 : Int) * (992920685789894850789952385099328521161315737293832563062482062632572885961869602543709272440935567573902897934202368060757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (67005495079428733211176783197213274010942604962550066307909428254819583876776146749834720460780256120194785421559603227848682001302233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanH0) = N3.frac (67005495079428733211176783197213274010942604962550066307909428254819583876776146749834720460780256120194785421559603227848682001302233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67483230069 : Int) * (8919701930711050868112541883809143434754490311517485093930272172880634373320033352568896541287573537187025287457814805256337852561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (601930297537077342493600839729491092493358160222965927109974632486292391889425446098160237469167682500748154555236576635107877824767363856709 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanP6) = N3.frac (601930297537077342493600839729491092493358160222965927109974632486292391889425446098160237469167682500748154555236576635107877824767363856709) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (601930297537077342493600839729491092493358160222965927109974632486292391889425446098160237469167682500748154555236576635107877824767363856709 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (601930297537077342493600839729491092493358160222965927109974632486292391889425446098160237469167682500748154555236576635107877824767363856709 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanP6) / (13 : Rat)) = N3.frac (601930297537077342493600839729491092493358160222965927109974632486292391889425446098160237469167682500748154555236576635107877824767363856709) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((67005495079428733211176783197213274010942604962550066307909428254819583876776146749834720460780256120194785421559603227848682001302233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (601930297537077342493600839729491092493358160222965927109974632486292391889425446098160237469167682500748154555236576635107877824767363856709 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanH0) - ((q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanP6) / (13 : Rat))) = N3.frac (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((67005495079428733211176783197213274010942604962550066307909428254819583876776146749834720460780256120194785421559603227848682001302233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (601930297537077342493600839729491092493358160222965927109974632486292391889425446098160237469167682500748154555236576635107877824767363856709 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1053060749748571217124895904643585351525887190373882368147604029818637160442995404920544034754459142457502762918388819225121868896738565363450993838698004816069 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanH0) + ((q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanP6) / (13 : Rat))) = N3.frac (1053060749748571217124895904643585351525887190373882368147604029818637160442995404920544034754459142457502762918388819225121868896738565363450993838698004816069) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33741615035 : Int) * 1099511627776 - (67483230069 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G026082P02AtanUp - q11EdgeS001G026082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1053060749748571217124895904643585351525887190373882368147604029818637160442995404920544034754459142457502762918388819225121868896738565363450993838698004816069 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanH0) + ((q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P02AtanUp - q11EdgeS001G026082P02AtanDown)) = N3.frac (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082P02AtanSeries.lo = N3.frac (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7a7cff1ddb60e4c
  have hBridge52 : q11EdgeS001G026082P02AtanSeries.hi = N3.frac (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28134560f6b60416
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanH0) - ((q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanP6) / (13 : Rat))) = q11EdgeS001G026082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanH0) + ((q11EdgeS001G026082P02AtanDown * q11EdgeS001G026082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P02AtanUp - q11EdgeS001G026082P02AtanDown)) = q11EdgeS001G026082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8bda21f8db148bf5 : q11EdgeS001G026082P02AtanShifted.lo = N3.frac (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1ac569b10f7bf51 : q11EdgeS001G026082P02AtanShifted.hi = N3.frac (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanShifted_exact : atanS q11EdgeS001G026082P02AtanReduced = q11EdgeS001G026082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082P02AtanReduced q11EdgeS001G026082P02AtanRatio q11EdgeS001G026082P02AtanIndex q11EdgeS001G026082P02AtanSeries q11EdgeS001G026082P02AtanShifted
    q11EdgeS001G026082P02AtanIndex_exact q11EdgeS001G026082P02AtanRatio_exact q11EdgeS001G026082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P02AtanSeries.lo = N3.frac (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7a7cff1ddb60e4c
  have hBridge5 : q11EdgeS001G026082P02AtanSeries.hi = N3.frac (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28134560f6b60416
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082P02AtanSeries.lo) = N3.frac (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082P02AtanSeries.hi) = N3.frac (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082P02AtanShifted.lo = N3.frac (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bda21f8db148bf5
  have hBridge17 : q11EdgeS001G026082P02AtanShifted.hi = N3.frac (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ac569b10f7bf51
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082P02AtanSeries.lo) = q11EdgeS001G026082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082P02AtanSeries.hi) = q11EdgeS001G026082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3b78dca2820037ad : q11EdgeS001G026082P02AtanPositive.lo = N3.frac (494611637485809708003701757870718698104823115737506975188727087478367438594882739780420055912876382031323997779144402156627537445280430845473522531091006707889657406129937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2912661f842e0685 : q11EdgeS001G026082P02AtanPositive.hi = N3.frac (494611637486107727700253203362318789433758212913427821864998628339246517730747764805425278059264603752618384758791979623315599498503881132100915334543967799932863287801701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P02AtanPositive_exact : atanP q11EdgeS001G026082P02AtanMagnitude = q11EdgeS001G026082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082P02AtanMagnitude q11EdgeS001G026082P02AtanReduced q11EdgeS001G026082P02AtanShifted q11EdgeS001G026082P02AtanPositive
    q11EdgeS001G026082P02AtanReduced_exact q11EdgeS001G026082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P02AtanMagnitude = N3.frac (9523527847223166055981) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (1 : Int) * 584512618650000000000 < (9523527847223166055981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8939015228573166055980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082P02AtanShifted.lo = N3.frac (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bda21f8db148bf5
  have hBridge24 : q11EdgeS001G026082P02AtanShifted.hi = N3.frac (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ac569b10f7bf51
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1053060749764195568619227445761650245661001987734154101851642210428687241025920390473336961683161274503335540234043753015384509044330282481725831706655987146949 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494611637485809708003701757870718698104823115737506975188727087478367438594882739780420055912876382031323997779144402156627537445280430845473522531091006707889657406129937423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P02AtanShifted.hi) = N3.frac (494611637485809708003701757870718698104823115737506975188727087478367438594882739780420055912876382031323997779144402156627537445280430845473522531091006707889657406129937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1053060749748570753638566801094031631453240598665741148261820658134873285762528390475402279896865646874119911659273293649042861364574556330385068767827835150139 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494611637486107727700253203362318789433758212913427821864998628339246517730747764805425278059264603752618384758791979623315599498503881132100915334543967799932863287801701361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P02AtanShifted.lo) = N3.frac (494611637486107727700253203362318789433758212913427821864998628339246517730747764805425278059264603752618384758791979623315599498503881132100915334543967799932863287801701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082P02AtanPositive.lo = N3.frac (494611637485809708003701757870718698104823115737506975188727087478367438594882739780420055912876382031323997779144402156627537445280430845473522531091006707889657406129937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b78dca2820037ad
  have hBridge46 : q11EdgeS001G026082P02AtanPositive.hi = N3.frac (494611637486107727700253203362318789433758212913427821864998628339246517730747764805425278059264603752618384758791979623315599498503881132100915334543967799932863287801701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2912661f842e0685
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (494611637485809708003701757870718698104823115737506975188727087478367438594882739780420055912876382031323997779144402156627537445280430845473522531091006707889657406129937423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494611637485809708003701757870718698104823115737506975188727087478367438594882739780420055912876382031323997779144402156627537445280430845473522531091006707889657406129937423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P02AtanShifted.hi) = q11EdgeS001G026082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (494611637486107727700253203362318789433758212913427821864998628339246517730747764805425278059264603752618384758791979623315599498503881132100915334543967799932863287801701361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494611637486107727700253203362318789433758212913427821864998628339246517730747764805425278059264603752618384758791979623315599498503881132100915334543967799932863287801701361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P02AtanShifted.lo) = q11EdgeS001G026082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082P02AtanValue_exact : atanI q11EdgeS001G026082P02AtanArgument = q11EdgeS001G026082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082P02AtanArgument q11EdgeS001G026082P02AtanMagnitude q11EdgeS001G026082P02AtanPositive q11EdgeS001G026082P02AtanValue
    q11EdgeS001G026082P02AtanMagnitude_exact q11EdgeS001G026082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P02AtanArgument = N3.frac (9523527847223166055981) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (0 : Int) * 584512618650000000000 ≤ (9523527847223166055981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9523527847223166055981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P02AtanPositive.lo = N3.frac (494611637485809708003701757870718698104823115737506975188727087478367438594882739780420055912876382031323997779144402156627537445280430845473522531091006707889657406129937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b78dca2820037ad
  have hBridge10 : q11EdgeS001G026082P02AtanPositive.hi = N3.frac (494611637486107727700253203362318789433758212913427821864998628339246517730747764805425278059264603752618384758791979623315599498503881132100915334543967799932863287801701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2912661f842e0685
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1659710140854 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (494611637485809708003701757870718698104823115737506975188727087478367438594882739780420055912876382031323997779144402156627537445280430845473522531091006707889657406129937423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 138674749489296371054965317632181209338852134084911179085435433627667796455154447722211934432677005179862830830681702121383235915220209412627784586185046008901416527748661248 rfl
  have hInt13 : (494611637485809708003701757870718698104823115737506975188727087478367438594882739780420055912876382031323997779144402156627537445280430845473522531091006707889657406129937423 : Int) * 1099511627776 < ((1659710140854 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188991650361107430133354971020261465798033734723999606341842032318755196564953475221603401809146000950940926250487060986639411465022918432010401025511491591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G026082P02AtanPositive.lo) = N3.frac (1659710140854) 1099511627776 := root129_rdn_cert (1659710140854 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1659710140856 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (494611637486107727700253203362318789433758212913427821864998628339246517730747764805425278059264603752618384758791979623315599498503881132100915334543967799932863287801701361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 138684471303481976061597980887430278755437026035441600187010626660117930505513429854194822205246028733427156962762462779973161039675508083502882734108369087319828135344603135 rfl
  have hInt17 : (494611637486107727700253203362318789433758212913427821864998628339246517730747764805425278059264603752618384758791979623315599498503881132100915334543967799932863287801701361 : Int) * 1099511627776 ≤ (1659710140856 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 188981928546921825126722307765012396381448842773469185240266839286305062514594493089620514036576977397376600118406300328049486340567619761135302877588168512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G026082P02AtanPositive.hi) = N3.frac (1659710140856) 1099511627776 := root129_rup_cert (1659710140856 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082P02AtanValue.lo = N3.frac (829855070427) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G026082P02AtanValue.hi = N3.frac (207463767607) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1659710140854 : Int) * 549755813888 = (829855070427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082P02AtanPositive.lo) = q11EdgeS001G026082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1659710140856 : Int) * 137438953472 = (207463767607 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082P02AtanPositive.hi) = q11EdgeS001G026082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082P02 : EV := ⟨⟨((-550919267355 : Rat) / 1099511627776), ((-68864908419 : Rat) / 137438953472)⟩, ⟨((707650918703 : Rat) / 1099511627776), ((44228182419 : Rat) / 68719476736)⟩, ⟨((829855070427 : Rat) / 549755813888), ((207463767607 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G026082P02AtU_exact : edge q11EdgeS001G026082P02U q11EdgeS001G026082Y = q11EdgeS001G026082P02 := by
  refine q11Edge082_exact q11EdgeS001G026082P02U q11EdgeS001G026082Y q11EdgeS001G026082P02LogArgument q11EdgeS001G026082P02AtanArgument q11EdgeS001G026082P02LogValue q11EdgeS001G026082P02AtanValue q11EdgeS001G026082P02
    q11EdgeS001G026082P02LogArgument_exact q11EdgeS001G026082P02AtanArgument_exact q11EdgeS001G026082P02LogValue_exact q11EdgeS001G026082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P02U = N3.frac (9523527847223166055981) (5013030071942223845000) := rfl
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
  have hInt18 : (0 : Int) * 5013030071942223845000 ≤ (9523527847223166055981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9523527847223166055981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082P02LogValue.lo = N3.frac (707650918703) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G026082P02LogValue.hi = N3.frac (44228182419) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (707650918703 : Int) * (1099511627776 : Int) = (707650918703 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.lo) = N3.frac (707650918703) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (44228182419 : Int) * (68719476736 : Int) = (44228182419 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.hi) = N3.frac (44228182419) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082P02AtanValue.lo = N3.frac (829855070427) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G026082P02AtanValue.hi = N3.frac (207463767607) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((707650918703 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-391860709073 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.lo) - (1 : Rat)) = N3.frac (-391860709073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5511884854491232925641311518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9523527847223166055981 : Int) * (-391860709073 : Int) * (5511884854491232925641311518720000 : Int) = (-3731896375089331064768739472615613 : Int) * 5013030071942223845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.lo) - (1 : Rat))) = N3.frac (-3731896375089331064768739472615613) (5511884854491232925641311518720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (829855070427 : Int) * (4306160042571275723157274624 : Int) = (757907437992603036974296875 : Int) * 1002606014388444769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082P02AtanValue.lo) = N3.frac (757907437992603036974296875) (4306160042571275723157274624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5511884854491232925641311518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5511884854491232925641311518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3731896375089331064768739472615613 : Int) * 4306160042571275723157274624 + (757907437992603036974296875 : Int) * 5511884854491232925641311518720000) * (5511884854491232925641311518720000 : Int) = (-2761774854458799177441639472615613 : Int) * 5511884854491232925641311518720000 * 4306160042571275723157274624 := rfl
  have hBridge57 : ((q11EdgeS001G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P02AtanValue.lo)) = N3.frac (-2761774854458799177441639472615613) (5511884854491232925641311518720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((44228182419 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-24491294317 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.hi) - (1 : Rat)) = N3.frac (-24491294317) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344492803405702057852581969920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9523527847223166055981 : Int) * (-24491294317 : Int) * (344492803405702057852581969920000 : Int) = (-233243523442487971057594769159977 : Int) * 5013030071942223845000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS001G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.hi) - (1 : Rat))) = N3.frac (-233243523442487971057594769159977) (344492803405702057852581969920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076540010642818930789318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (207463767607 : Int) * (1076540010642818930789318656 : Int) = (189476859498379084485234375 : Int) * 1002606014388444769 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082P02AtanValue.hi) = N3.frac (189476859498379084485234375) (1076540010642818930789318656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344492803405702057852581969920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076540010642818930789318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344492803405702057852581969920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-233243523442487971057594769159977 : Int) * 1076540010642818930789318656 + (189476859498379084485234375 : Int) * 344492803405702057852581969920000) * (344492803405702057852581969920000 : Int) = (-172610928403006664022319769159977 : Int) * 344492803405702057852581969920000 * 1076540010642818930789318656 := rfl
  have hBridge77 : ((q11EdgeS001G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P02AtanValue.hi)) = N3.frac (-172610928403006664022319769159977) (344492803405702057852581969920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5511884854491232925641311518720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-550919267355 : Int) * 5511884854491232925641311518720000 ≤ (-2761774854458799177441639472615613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4611049549817659636817941403533312 rfl
  have hInt80 : (-2761774854458799177441639472615613 : Int) * 1099511627776 < ((-550919267355 : Int)+1) * 5511884854491232925641311518720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900835304673573288823370115186687 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P02AtanValue.lo))) = N3.frac (-550919267355) 1099511627776 := root129_rdn_cert (-550919267355 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344492803405702057852581969920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-550919267352 : Int)-1) * 344492803405702057852581969920000 < (-172610928403006664022319769159977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333991642992534363033008601038847 rfl
  have hInt84 : (-172610928403006664022319769159977 : Int) * 1099511627776 ≤ (-550919267352 : Int) * 344492803405702057852581969920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10501160413167694819573368881152 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P02AtanValue.hi))) = N3.frac (-550919267352) 1099511627776 := root129_rup_cert (-550919267352 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082P02.g.lo = N3.frac (-550919267355) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-550919267355 : Int) * 1099511627776 = (-550919267355 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P02AtanValue.lo))) = q11EdgeS001G026082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082P02.g.hi = N3.frac (-68864908419) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-550919267352 : Int) * 137438953472 = (-68864908419 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P02AtanValue.hi))) = q11EdgeS001G026082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082P02.l.lo = N3.frac (707650918703) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (707650918703 : Int) * 1099511627776 = (707650918703 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.lo) = q11EdgeS001G026082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082P02.l.hi = N3.frac (44228182419) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (44228182419 : Int) * 68719476736 = (44228182419 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P02LogValue.hi) = q11EdgeS001G026082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082P02.a.lo = N3.frac (829855070427) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (829855070427 : Int) * 549755813888 = (829855070427 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G026082P02AtanValue.lo = q11EdgeS001G026082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082P02.a.hi = N3.frac (207463767607) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (207463767607 : Int) * 137438953472 = (207463767607 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G026082P02AtanValue.hi = q11EdgeS001G026082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082P02_exact : edge (q11EdgeS001G026082X - pinnedEdge 2) q11EdgeS001G026082Y = q11EdgeS001G026082P02 := by
  rw [q11EdgeS001G026082P02U_exact]
  exact q11EdgeS001G026082P02AtU_exact

end Li2Lean.P0.Q11Data
end
