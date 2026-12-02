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
def q11EdgeS001G026082P08U : Rat := ((5763755293266498172231 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082P08LogArgument : Rat := ((33562530082018656678436025013168463739517361 : Rat) / 25130470502197057979084271764086584025000000)
def q11EdgeS001G026082P08AtanArgument : Rat := ((5763755293266498172231 : Rat) / 584512618650000000000)
theorem q11EdgeS001G026082P08U_exact : q11EdgeS001G026082X - pinnedEdge 8 = q11EdgeS001G026082P08U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 32 - (40 : Int) * 5013030071942223845000) * (5013030071942223845000 : Int) = (5763755293266498172231 : Int) * 5013030071942223845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G026082X - pinnedEdge 8) = N3.frac (5763755293266498172231) (5013030071942223845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082P08U = N3.frac (5763755293266498172231) (5013030071942223845000) := rfl
  have hInt9 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5763755293266498172231 : Int) * 5013030071942223845000 = (5763755293266498172231 : Int) * 5013030071942223845000 := rfl
  have hBridge12 : (q11EdgeS001G026082X - pinnedEdge 8) = q11EdgeS001G026082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082P08LogArgument_exact : q11EdgeS001G026082P08U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082P08LogArgument := by
  have hBridge1 : q11EdgeS001G026082P08U = N3.frac (5763755293266498172231) (5013030071942223845000) := rfl
  have hInt2 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5763755293266498172231 : Int) * (5763755293266498172231 : Int) * (25130470502197057979084271764086584025000000 : Int) = (33220875080657576350613525013168463739517361 : Int) * 5013030071942223845000 * 5013030071942223845000 := rfl
  have hBridge6 : (q11EdgeS001G026082P08U * q11EdgeS001G026082P08U) = N3.frac (33220875080657576350613525013168463739517361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08U ^ 2) = (q11EdgeS001G026082P08U * q11EdgeS001G026082P08U) := pow_two q11EdgeS001G026082P08U
  have hBridge8 : (q11EdgeS001G026082P08U ^ 2) = N3.frac (33220875080657576350613525013168463739517361) (25130470502197057979084271764086584025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33220875080657576350613525013168463739517361 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 25130470502197057979084271764086584025000000) * (25130470502197057979084271764086584025000000 : Int) = (33562530082018656678436025013168463739517361 : Int) * 25130470502197057979084271764086584025000000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082P08U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (33562530082018656678436025013168463739517361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082P08LogArgument = N3.frac (33562530082018656678436025013168463739517361) (25130470502197057979084271764086584025000000) := rfl
  have hInt23 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33562530082018656678436025013168463739517361 : Int) * 25130470502197057979084271764086584025000000 = (33562530082018656678436025013168463739517361 : Int) * 25130470502197057979084271764086584025000000 := rfl
  have hBridge26 : ((q11EdgeS001G026082P08U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082P08AtanArgument_exact : q11EdgeS001G026082P08U / q11EdgeS001G026082Y = q11EdgeS001G026082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G026082P08U = N3.frac (5763755293266498172231) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5763755293266498172231 : Int) * 1002606014388444769 * (584512618650000000000 : Int) = (5763755293266498172231 : Int) * 5013030071942223845000 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082P08U / q11EdgeS001G026082Y) = N3.frac (5763755293266498172231) (584512618650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082P08AtanArgument = N3.frac (5763755293266498172231) (584512618650000000000) := rfl
  have hInt10 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5763755293266498172231 : Int) * 584512618650000000000 = (5763755293266498172231 : Int) * 584512618650000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082P08U / q11EdgeS001G026082Y) = q11EdgeS001G026082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082P08LogK : Int := 1
def q11EdgeS001G026082P08LogDown : Rat := ((183554024981 : Rat) / 274877906944)
def q11EdgeS001G026082P08LogUp : Rat := ((734216099925 : Rat) / 1099511627776)
def q11EdgeS001G026082P08LogY : Rat := ((-91323881963 : Rat) / 458431931925)
theorem q11EdgeS001G026082P08LogK_exact : logRed q11EdgeS001G026082P08LogArgument = q11EdgeS001G026082P08LogK := by
  have hBridge1 : q11EdgeS001G026082P08LogArgument = N3.frac (33562530082018656678436025013168463739517361) (25130470502197057979084271764086584025000000) := rfl
  have hInt2 : (25130470502197057979084271764086584025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4778781508359091492080149711718362013156241 : Int) * 33562530082018656678436025013168463739517361 + (-6382212307392908078536784177247338333954145 : Int) * 25130470502197057979084271764086584025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082P08LogArgument.num = (33562530082018656678436025013168463739517361 : Int) ∧ q11EdgeS001G026082P08LogArgument.den = (25130470502197057979084271764086584025000000 : Nat) := N3.canonical hInt2 (4778781508359091492080149711718362013156241) (-6382212307392908078536784177247338333954145) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33562530082018656678436025013168463739517361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33562530082018656678436025013168463739517361 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33562530082018656678436025013168463739517361 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25130470502197057979084271764086584025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25130470502197057979084271764086584025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25130470502197057979084271764086584025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33562530082018656678436025013168463739517361 : Int) * 1 * (25130470502197057979084271764086584025000000 : Int) = (33562530082018656678436025013168463739517361 : Int) * 25130470502197057979084271764086584025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082P08LogArgument / pow2z (0 : Int)) = N3.frac (33562530082018656678436025013168463739517361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt41 : (4 : Int) * 25130470502197057979084271764086584025000000 < (33562530082018656678436025013168463739517361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165708237267738118970987983159055118552082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G026082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G026082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33562530082018656678436025013168463739517361 : Int) - (Nat.log2 25130470502197057979084271764086584025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G026082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G026082P08LogDown_exact : rdn (q11EdgeS001G026082P08LogArgument / pow2z q11EdgeS001G026082P08LogK) = q11EdgeS001G026082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G026082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P08LogArgument = N3.frac (33562530082018656678436025013168463739517361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50260941004394115958168543528173168050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33562530082018656678436025013168463739517361 : Int) * 1 * (50260941004394115958168543528173168050000000 : Int) = (33562530082018656678436025013168463739517361 : Int) * 25130470502197057979084271764086584025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P08LogArgument / pow2z q11EdgeS001G026082P08LogK) = N3.frac (33562530082018656678436025013168463739517361) (50260941004394115958168543528173168050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50260941004394115958168543528173168050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734216099924 : Int) * 50260941004394115958168543528173168050000000 ≤ (33562530082018656678436025013168463739517361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4800827087768900993175139371521421521819136 rfl
  have hInt18 : (33562530082018656678436025013168463739517361 : Int) * 1099511627776 < ((734216099924 : Int)+1) * 50260941004394115958168543528173168050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45460113916625214964993404156651746528180863 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082P08LogArgument / pow2z q11EdgeS001G026082P08LogK)) = N3.frac (734216099924) 1099511627776 := root129_rdn_cert (734216099924 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P08LogDown = N3.frac (183554024981) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734216099924 : Int) * 274877906944 = (183554024981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082P08LogArgument / pow2z q11EdgeS001G026082P08LogK)) = q11EdgeS001G026082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P08LogUp_exact : rup (q11EdgeS001G026082P08LogArgument / pow2z q11EdgeS001G026082P08LogK) = q11EdgeS001G026082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G026082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P08LogArgument = N3.frac (33562530082018656678436025013168463739517361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50260941004394115958168543528173168050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33562530082018656678436025013168463739517361 : Int) * 1 * (50260941004394115958168543528173168050000000 : Int) = (33562530082018656678436025013168463739517361 : Int) * 25130470502197057979084271764086584025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P08LogArgument / pow2z q11EdgeS001G026082P08LogK) = N3.frac (33562530082018656678436025013168463739517361) (50260941004394115958168543528173168050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50260941004394115958168543528173168050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734216099925 : Int)-1) * 50260941004394115958168543528173168050000000 < (33562530082018656678436025013168463739517361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4800827087768900993175139371521421521819135 rfl
  have hInt18 : (33562530082018656678436025013168463739517361 : Int) * 1099511627776 ≤ (734216099925 : Int) * 50260941004394115958168543528173168050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45460113916625214964993404156651746528180864 rfl
  have hBridge19 : (rup (q11EdgeS001G026082P08LogArgument / pow2z q11EdgeS001G026082P08LogK)) = N3.frac (734216099925) 1099511627776 := root129_rup_cert (734216099925 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P08LogUp = N3.frac (734216099925) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734216099925 : Int) * 1099511627776 = (734216099925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082P08LogArgument / pow2z q11EdgeS001G026082P08LogK)) = q11EdgeS001G026082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P08LogY_exact : logCoordinate q11EdgeS001G026082P08LogDown = q11EdgeS001G026082P08LogY := by
  have hBridge1 : q11EdgeS001G026082P08LogDown = N3.frac (183554024981) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183554024981 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91323881963 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082P08LogDown - (1 : Rat)) = N3.frac (-91323881963) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183554024981 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458431931925 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082P08LogDown + (1 : Rat)) = N3.frac (458431931925) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91323881963 : Int) * 274877906944 * (458431931925 : Int) = (-91323881963 : Int) * 274877906944 * (458431931925 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082P08LogDown - (1 : Rat)) / (q11EdgeS001G026082P08LogDown + (1 : Rat))) = N3.frac (-91323881963) (458431931925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082P08LogDown = ((q11EdgeS001G026082P08LogDown - (1 : Rat)) / (q11EdgeS001G026082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082P08LogDown = N3.frac (-91323881963) (458431931925) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt23 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91323881963 : Int) * 458431931925 = (-91323881963 : Int) * 458431931925 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082P08LogDown = q11EdgeS001G026082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082P08LogH0 : Rat := ((31995248756419252922813328366247120232858919480570072029168112335216523377732962201615653738533763326930100052631243068 : Rat) / 31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125)
def q11EdgeS001G026082P08LogH1 : Rat := ((51295976518316716822386450912512500894177269344746547396541838893876346239859883149944138046447 : Rat) / 150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125)
def q11EdgeS001G026082P08LogH2 : Rat := ((147126346972223126308598771075068008101852027059564376679934271105387488 : Rat) / 714726507068643817669950218672295993070091658209406896149534094970703125)
def q11EdgeS001G026082P08LogH3 : Rat := ((501321316805816917781810832556245062290267461127 : Rat) / 3400871070148739428222971032639917688658186328125)
def q11EdgeS001G026082P08LogH4 : Rat := ((265202073449388198540244 : Rat) / 2311758198293366176261875)
def q11EdgeS001G026082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P08LogP1 : Rat := ((8340051416791956733369 : Rat) / 210159836208487834205625)
def q11EdgeS001G026082P08LogP2 : Rat := ((69556457634733524807716921268536497358090161 : Rat) / 44167156755178434132765857566752177774781640625)
def q11EdgeS001G026082P08LogP3 : Rat := ((580104433043589049328393439452328947849716030390784158550139282409 : Rat) / 9282162429462906722986366476263584325585605950771518131812131103515625)
def q11EdgeS001G026082P08LogP4 : Rat := ((4838100798692479652379438119603280977661291256396856319029016979980126018440597405005921 : Rat) / 1950737735836503986649656064465228527717720266374159617255068523345973897987371899566650390625)
def q11EdgeS001G026082P08LogP5 : Rat := ((40350009420717512377620766710566641357294606836584313486201036964470359653342240771610736700675483483263277849 : Rat) / 409966723049116086295375249204750697067832937789608777566355772980116878913360804208875726629855762925052642822265625)
def q11EdgeS001G026082P08LogP6 : Rat := ((336521153236823890493213419210179346198666624460923097503641342506478590208888590026170553465739259210989029360503783293489456843281 : Rat) / 86158539366932730825685405804583902085056682040651885555691237942340205802365963791888833409477719025668762739819741987891256809234619140625)
theorem q11EdgeS001G026082P08LogH6_exact : hsum (q11EdgeS001G026082P08LogY ^ 2) 6 0 = q11EdgeS001G026082P08LogH6 := by
  have hBridge1 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt2 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge6 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge8 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082P08LogH5_exact : hsum (q11EdgeS001G026082P08LogY ^ 2) 5 1 = q11EdgeS001G026082P08LogH5 := by
  have hBridge1 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt2 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge6 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge8 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8340051416791956733369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210159836208487834205625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH6)) = q11EdgeS001G026082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P08LogY ^ 2) 5 0 q11EdgeS001G026082P08LogH6 q11EdgeS001G026082P08LogH5 q11EdgeS001G026082P08LogH6_exact hBridge32
theorem q11EdgeS001G026082P08LogH4_exact : hsum (q11EdgeS001G026082P08LogY ^ 2) 4 2 = q11EdgeS001G026082P08LogH4 := by
  have hBridge1 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt2 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge6 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge8 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P08LogH4 = N3.frac (265202073449388198540244) (2311758198293366176261875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2311758198293366176261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8340051416791956733369 : Int) * (1 : Int) * (2311758198293366176261875 : Int) = (8340051416791956733369 : Int) * 210159836208487834205625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH5) = N3.frac (8340051416791956733369) (2311758198293366176261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2311758198293366176261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2311758198293366176261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2311758198293366176261875 + (8340051416791956733369 : Int) * 9) * (2311758198293366176261875 : Int) = (265202073449388198540244 : Int) * 9 * 2311758198293366176261875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH5)) = N3.frac (265202073449388198540244) (2311758198293366176261875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2311758198293366176261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2311758198293366176261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (265202073449388198540244 : Int) * 2311758198293366176261875 = (265202073449388198540244 : Int) * 2311758198293366176261875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH5)) = q11EdgeS001G026082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P08LogY ^ 2) 4 1 q11EdgeS001G026082P08LogH5 q11EdgeS001G026082P08LogH4 q11EdgeS001G026082P08LogH5_exact hBridge32
theorem q11EdgeS001G026082P08LogH3_exact : hsum (q11EdgeS001G026082P08LogY ^ 2) 3 3 = q11EdgeS001G026082P08LogH3 := by
  have hBridge1 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt2 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge6 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge8 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P08LogH3 = N3.frac (501321316805816917781810832556245062290267461127) (3400871070148739428222971032639917688658186328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P08LogH4 = N3.frac (265202073449388198540244) (2311758198293366176261875) := rfl
  have hInt19 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2311758198293366176261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (485838724306962775460424433234273955522598046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8340051416791956733369 : Int) * (265202073449388198540244 : Int) * (485838724306962775460424433234273955522598046875 : Int) = (2211798928407734617340914188853015252524202036 : Int) * 210159836208487834205625 * 2311758198293366176261875 := rfl
  have hBridge23 : ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH4) = N3.frac (2211798928407734617340914188853015252524202036) (485838724306962775460424433234273955522598046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (485838724306962775460424433234273955522598046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3400871070148739428222971032639917688658186328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 485838724306962775460424433234273955522598046875 + (2211798928407734617340914188853015252524202036 : Int) * 7) * (3400871070148739428222971032639917688658186328125 : Int) = (501321316805816917781810832556245062290267461127 : Int) * 7 * 485838724306962775460424433234273955522598046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH4)) = N3.frac (501321316805816917781810832556245062290267461127) (3400871070148739428222971032639917688658186328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3400871070148739428222971032639917688658186328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3400871070148739428222971032639917688658186328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (501321316805816917781810832556245062290267461127 : Int) * 3400871070148739428222971032639917688658186328125 = (501321316805816917781810832556245062290267461127 : Int) * 3400871070148739428222971032639917688658186328125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH4)) = q11EdgeS001G026082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P08LogY ^ 2) 3 2 q11EdgeS001G026082P08LogH4 q11EdgeS001G026082P08LogH3 q11EdgeS001G026082P08LogH4_exact hBridge32
theorem q11EdgeS001G026082P08LogH2_exact : hsum (q11EdgeS001G026082P08LogY ^ 2) 2 4 = q11EdgeS001G026082P08LogH2 := by
  have hBridge1 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt2 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge6 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge8 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P08LogH2 = N3.frac (147126346972223126308598771075068008101852027059564376679934271105387488) (714726507068643817669950218672295993070091658209406896149534094970703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P08LogH3 = N3.frac (501321316805816917781810832556245062290267461127) (3400871070148739428222971032639917688658186328125) := rfl
  have hInt19 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3400871070148739428222971032639917688658186328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (714726507068643817669950218672295993070091658209406896149534094970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8340051416791956733369 : Int) * (501321316805816917781810832556245062290267461127 : Int) * (714726507068643817669950218672295993070091658209406896149534094970703125 : Int) = (4181045558494362774608727340608809487833695417682997450027452111246863 : Int) * 210159836208487834205625 * 3400871070148739428222971032639917688658186328125 := rfl
  have hBridge23 : ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH3) = N3.frac (4181045558494362774608727340608809487833695417682997450027452111246863) (714726507068643817669950218672295993070091658209406896149534094970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (714726507068643817669950218672295993070091658209406896149534094970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (714726507068643817669950218672295993070091658209406896149534094970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 714726507068643817669950218672295993070091658209406896149534094970703125 + (4181045558494362774608727340608809487833695417682997450027452111246863 : Int) * 5) * (714726507068643817669950218672295993070091658209406896149534094970703125 : Int) = (147126346972223126308598771075068008101852027059564376679934271105387488 : Int) * 5 * 714726507068643817669950218672295993070091658209406896149534094970703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH3)) = N3.frac (147126346972223126308598771075068008101852027059564376679934271105387488) (714726507068643817669950218672295993070091658209406896149534094970703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (714726507068643817669950218672295993070091658209406896149534094970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (714726507068643817669950218672295993070091658209406896149534094970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147126346972223126308598771075068008101852027059564376679934271105387488 : Int) * 714726507068643817669950218672295993070091658209406896149534094970703125 = (147126346972223126308598771075068008101852027059564376679934271105387488 : Int) * 714726507068643817669950218672295993070091658209406896149534094970703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH3)) = q11EdgeS001G026082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P08LogY ^ 2) 2 3 q11EdgeS001G026082P08LogH3 q11EdgeS001G026082P08LogH2 q11EdgeS001G026082P08LogH3_exact hBridge32
theorem q11EdgeS001G026082P08LogH1_exact : hsum (q11EdgeS001G026082P08LogY ^ 2) 1 5 = q11EdgeS001G026082P08LogH1 := by
  have hBridge1 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt2 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge6 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge8 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P08LogH1 = N3.frac (51295976518316716822386450912512500894177269344746547396541838893876346239859883149944138046447) (150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P08LogH2 = N3.frac (147126346972223126308598771075068008101852027059564376679934271105387488) (714726507068643817669950218672295993070091658209406896149534094970703125) := rfl
  have hInt19 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (714726507068643817669950218672295993070091658209406896149534094970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8340051416791956733369 : Int) * (147126346972223126308598771075068008101852027059564376679934271105387488 : Int) * (150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 : Int) = (1227041298513114498378611924571635349422449174476450553661746794663016191517337727733444687072 : Int) * 210159836208487834205625 * 714726507068643817669950218672295993070091658209406896149534094970703125 := rfl
  have hBridge23 : ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH2) = N3.frac (1227041298513114498378611924571635349422449174476450553661746794663016191517337727733444687072) (150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 + (1227041298513114498378611924571635349422449174476450553661746794663016191517337727733444687072 : Int) * 3) * (150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 : Int) = (51295976518316716822386450912512500894177269344746547396541838893876346239859883149944138046447 : Int) * 3 * 150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH2)) = N3.frac (51295976518316716822386450912512500894177269344746547396541838893876346239859883149944138046447) (150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51295976518316716822386450912512500894177269344746547396541838893876346239859883149944138046447 : Int) * 150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 = (51295976518316716822386450912512500894177269344746547396541838893876346239859883149944138046447 : Int) * 150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH2)) = q11EdgeS001G026082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P08LogY ^ 2) 1 4 q11EdgeS001G026082P08LogH2 q11EdgeS001G026082P08LogH1 q11EdgeS001G026082P08LogH2_exact hBridge32
theorem q11EdgeS001G026082P08LogH0_exact : hsum (q11EdgeS001G026082P08LogY ^ 2) 0 6 = q11EdgeS001G026082P08LogH0 := by
  have hBridge1 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt2 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge6 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge8 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P08LogH0 = N3.frac (31995248756419252922813328366247120232858919480570072029168112335216523377732962201615653738533763326930100052631243068) (31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P08LogH1 = N3.frac (51295976518316716822386450912512500894177269344746547396541838893876346239859883149944138046447) (150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125) := rfl
  have hInt19 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8340051416791956733369 : Int) * (51295976518316716822386450912512500894177269344746547396541838893876346239859883149944138046447 : Int) * (31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 : Int) = (427811081637314278069434177481316558635783270770196156558717815747523701404180277532222788034869581701046555316789943 : Int) * 210159836208487834205625 * 150206805659410806972023516963822596634264460510810290528640276297639990145027636266632080078125 := rfl
  have hBridge23 : ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH1) = N3.frac (427811081637314278069434177481316558635783270770196156558717815747523701404180277532222788034869581701046555316789943) (31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 + (427811081637314278069434177481316558635783270770196156558717815747523701404180277532222788034869581701046555316789943 : Int) * 1) * (31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 : Int) = (31995248756419252922813328366247120232858919480570072029168112335216523377732962201615653738533763326930100052631243068 : Int) * 1 * 31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH1)) = N3.frac (31995248756419252922813328366247120232858919480570072029168112335216523377732962201615653738533763326930100052631243068) (31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31995248756419252922813328366247120232858919480570072029168112335216523377732962201615653738533763326930100052631243068 : Int) * 31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 = (31995248756419252922813328366247120232858919480570072029168112335216523377732962201615653738533763326930100052631243068 : Int) * 31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P08LogY ^ 2) * q11EdgeS001G026082P08LogH1)) = q11EdgeS001G026082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P08LogY ^ 2) 0 5 q11EdgeS001G026082P08LogH1 q11EdgeS001G026082P08LogH0 q11EdgeS001G026082P08LogH1_exact hBridge32
theorem q11EdgeS001G026082P08LogP0_exact : (q11EdgeS001G026082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P08LogP0 := by
  have hBridge1 : q11EdgeS001G026082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082P08LogP1_exact : (q11EdgeS001G026082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P08LogP1 := by
  have hBridge1 : q11EdgeS001G026082P08LogP1 = N3.frac (8340051416791956733369) (210159836208487834205625) := rfl
  have hBridge2 : q11EdgeS001G026082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt4 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge8 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge10 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8340051416791956733369 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 1 * 210159836208487834205625 := rfl
  have hBridge15 : (q11EdgeS001G026082P08LogP0 * (q11EdgeS001G026082P08LogY ^ 2)) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8340051416791956733369 : Int) * 210159836208487834205625 = (8340051416791956733369 : Int) * 210159836208487834205625 := rfl
  have hBridge19 : (q11EdgeS001G026082P08LogP0 * (q11EdgeS001G026082P08LogY ^ 2)) = q11EdgeS001G026082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P08LogY ^ 2) 0 q11EdgeS001G026082P08LogP0 q11EdgeS001G026082P08LogP1 q11EdgeS001G026082P08LogP0_exact hBridge19
theorem q11EdgeS001G026082P08LogP2_exact : (q11EdgeS001G026082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P08LogP2 := by
  have hBridge1 : q11EdgeS001G026082P08LogP2 = N3.frac (69556457634733524807716921268536497358090161) (44167156755178434132765857566752177774781640625) := rfl
  have hBridge2 : q11EdgeS001G026082P08LogP1 = N3.frac (8340051416791956733369) (210159836208487834205625) := rfl
  have hBridge3 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt4 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge8 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge10 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge9.trans hBridge8
  have hInt11 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44167156755178434132765857566752177774781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8340051416791956733369 : Int) * (8340051416791956733369 : Int) * (44167156755178434132765857566752177774781640625 : Int) = (69556457634733524807716921268536497358090161 : Int) * 210159836208487834205625 * 210159836208487834205625 := rfl
  have hBridge15 : (q11EdgeS001G026082P08LogP1 * (q11EdgeS001G026082P08LogY ^ 2)) = N3.frac (69556457634733524807716921268536497358090161) (44167156755178434132765857566752177774781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44167156755178434132765857566752177774781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44167156755178434132765857566752177774781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69556457634733524807716921268536497358090161 : Int) * 44167156755178434132765857566752177774781640625 = (69556457634733524807716921268536497358090161 : Int) * 44167156755178434132765857566752177774781640625 := rfl
  have hBridge19 : (q11EdgeS001G026082P08LogP1 * (q11EdgeS001G026082P08LogY ^ 2)) = q11EdgeS001G026082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P08LogY ^ 2) 1 q11EdgeS001G026082P08LogP1 q11EdgeS001G026082P08LogP2 q11EdgeS001G026082P08LogP1_exact hBridge19
theorem q11EdgeS001G026082P08LogP3_exact : (q11EdgeS001G026082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P08LogP3 := by
  have hBridge1 : q11EdgeS001G026082P08LogP3 = N3.frac (580104433043589049328393439452328947849716030390784158550139282409) (9282162429462906722986366476263584325585605950771518131812131103515625) := rfl
  have hBridge2 : q11EdgeS001G026082P08LogP2 = N3.frac (69556457634733524807716921268536497358090161) (44167156755178434132765857566752177774781640625) := rfl
  have hBridge3 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt4 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge8 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge10 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge9.trans hBridge8
  have hInt11 : (44167156755178434132765857566752177774781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9282162429462906722986366476263584325585605950771518131812131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69556457634733524807716921268536497358090161 : Int) * (8340051416791956733369 : Int) * (9282162429462906722986366476263584325585605950771518131812131103515625 : Int) = (580104433043589049328393439452328947849716030390784158550139282409 : Int) * 44167156755178434132765857566752177774781640625 * 210159836208487834205625 := rfl
  have hBridge15 : (q11EdgeS001G026082P08LogP2 * (q11EdgeS001G026082P08LogY ^ 2)) = N3.frac (580104433043589049328393439452328947849716030390784158550139282409) (9282162429462906722986366476263584325585605950771518131812131103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9282162429462906722986366476263584325585605950771518131812131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9282162429462906722986366476263584325585605950771518131812131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (580104433043589049328393439452328947849716030390784158550139282409 : Int) * 9282162429462906722986366476263584325585605950771518131812131103515625 = (580104433043589049328393439452328947849716030390784158550139282409 : Int) * 9282162429462906722986366476263584325585605950771518131812131103515625 := rfl
  have hBridge19 : (q11EdgeS001G026082P08LogP2 * (q11EdgeS001G026082P08LogY ^ 2)) = q11EdgeS001G026082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P08LogY ^ 2) 2 q11EdgeS001G026082P08LogP2 q11EdgeS001G026082P08LogP3 q11EdgeS001G026082P08LogP2_exact hBridge19
theorem q11EdgeS001G026082P08LogP4_exact : (q11EdgeS001G026082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P08LogP4 := by
  have hBridge1 : q11EdgeS001G026082P08LogP4 = N3.frac (4838100798692479652379438119603280977661291256396856319029016979980126018440597405005921) (1950737735836503986649656064465228527717720266374159617255068523345973897987371899566650390625) := rfl
  have hBridge2 : q11EdgeS001G026082P08LogP3 = N3.frac (580104433043589049328393439452328947849716030390784158550139282409) (9282162429462906722986366476263584325585605950771518131812131103515625) := rfl
  have hBridge3 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt4 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge8 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge10 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge9.trans hBridge8
  have hInt11 : (9282162429462906722986366476263584325585605950771518131812131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1950737735836503986649656064465228527717720266374159617255068523345973897987371899566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (580104433043589049328393439452328947849716030390784158550139282409 : Int) * (8340051416791956733369 : Int) * (1950737735836503986649656064465228527717720266374159617255068523345973897987371899566650390625 : Int) = (4838100798692479652379438119603280977661291256396856319029016979980126018440597405005921 : Int) * 9282162429462906722986366476263584325585605950771518131812131103515625 * 210159836208487834205625 := rfl
  have hBridge15 : (q11EdgeS001G026082P08LogP3 * (q11EdgeS001G026082P08LogY ^ 2)) = N3.frac (4838100798692479652379438119603280977661291256396856319029016979980126018440597405005921) (1950737735836503986649656064465228527717720266374159617255068523345973897987371899566650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1950737735836503986649656064465228527717720266374159617255068523345973897987371899566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1950737735836503986649656064465228527717720266374159617255068523345973897987371899566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4838100798692479652379438119603280977661291256396856319029016979980126018440597405005921 : Int) * 1950737735836503986649656064465228527717720266374159617255068523345973897987371899566650390625 = (4838100798692479652379438119603280977661291256396856319029016979980126018440597405005921 : Int) * 1950737735836503986649656064465228527717720266374159617255068523345973897987371899566650390625 := rfl
  have hBridge19 : (q11EdgeS001G026082P08LogP3 * (q11EdgeS001G026082P08LogY ^ 2)) = q11EdgeS001G026082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P08LogY ^ 2) 3 q11EdgeS001G026082P08LogP3 q11EdgeS001G026082P08LogP4 q11EdgeS001G026082P08LogP3_exact hBridge19
theorem q11EdgeS001G026082P08LogP5_exact : (q11EdgeS001G026082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P08LogP5 := by
  have hBridge1 : q11EdgeS001G026082P08LogP5 = N3.frac (40350009420717512377620766710566641357294606836584313486201036964470359653342240771610736700675483483263277849) (409966723049116086295375249204750697067832937789608777566355772980116878913360804208875726629855762925052642822265625) := rfl
  have hBridge2 : q11EdgeS001G026082P08LogP4 = N3.frac (4838100798692479652379438119603280977661291256396856319029016979980126018440597405005921) (1950737735836503986649656064465228527717720266374159617255068523345973897987371899566650390625) := rfl
  have hBridge3 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt4 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge8 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge10 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge9.trans hBridge8
  have hInt11 : (1950737735836503986649656064465228527717720266374159617255068523345973897987371899566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (409966723049116086295375249204750697067832937789608777566355772980116878913360804208875726629855762925052642822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4838100798692479652379438119603280977661291256396856319029016979980126018440597405005921 : Int) * (8340051416791956733369 : Int) * (409966723049116086295375249204750697067832937789608777566355772980116878913360804208875726629855762925052642822265625 : Int) = (40350009420717512377620766710566641357294606836584313486201036964470359653342240771610736700675483483263277849 : Int) * 1950737735836503986649656064465228527717720266374159617255068523345973897987371899566650390625 * 210159836208487834205625 := rfl
  have hBridge15 : (q11EdgeS001G026082P08LogP4 * (q11EdgeS001G026082P08LogY ^ 2)) = N3.frac (40350009420717512377620766710566641357294606836584313486201036964470359653342240771610736700675483483263277849) (409966723049116086295375249204750697067832937789608777566355772980116878913360804208875726629855762925052642822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (409966723049116086295375249204750697067832937789608777566355772980116878913360804208875726629855762925052642822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (409966723049116086295375249204750697067832937789608777566355772980116878913360804208875726629855762925052642822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40350009420717512377620766710566641357294606836584313486201036964470359653342240771610736700675483483263277849 : Int) * 409966723049116086295375249204750697067832937789608777566355772980116878913360804208875726629855762925052642822265625 = (40350009420717512377620766710566641357294606836584313486201036964470359653342240771610736700675483483263277849 : Int) * 409966723049116086295375249204750697067832937789608777566355772980116878913360804208875726629855762925052642822265625 := rfl
  have hBridge19 : (q11EdgeS001G026082P08LogP4 * (q11EdgeS001G026082P08LogY ^ 2)) = q11EdgeS001G026082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P08LogY ^ 2) 4 q11EdgeS001G026082P08LogP4 q11EdgeS001G026082P08LogP5 q11EdgeS001G026082P08LogP4_exact hBridge19
theorem q11EdgeS001G026082P08LogP6_exact : (q11EdgeS001G026082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P08LogP6 := by
  have hBridge1 : q11EdgeS001G026082P08LogP6 = N3.frac (336521153236823890493213419210179346198666624460923097503641342506478590208888590026170553465739259210989029360503783293489456843281) (86158539366932730825685405804583902085056682040651885555691237942340205802365963791888833409477719025668762739819741987891256809234619140625) := rfl
  have hBridge2 : q11EdgeS001G026082P08LogP5 = N3.frac (40350009420717512377620766710566641357294606836584313486201036964470359653342240771610736700675483483263277849) (409966723049116086295375249204750697067832937789608777566355772980116878913360804208875726629855762925052642822265625) := rfl
  have hBridge3 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hInt4 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge8 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge10 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge9.trans hBridge8
  have hInt11 : (409966723049116086295375249204750697067832937789608777566355772980116878913360804208875726629855762925052642822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86158539366932730825685405804583902085056682040651885555691237942340205802365963791888833409477719025668762739819741987891256809234619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40350009420717512377620766710566641357294606836584313486201036964470359653342240771610736700675483483263277849 : Int) * (8340051416791956733369 : Int) * (86158539366932730825685405804583902085056682040651885555691237942340205802365963791888833409477719025668762739819741987891256809234619140625 : Int) = (336521153236823890493213419210179346198666624460923097503641342506478590208888590026170553465739259210989029360503783293489456843281 : Int) * 409966723049116086295375249204750697067832937789608777566355772980116878913360804208875726629855762925052642822265625 * 210159836208487834205625 := rfl
  have hBridge15 : (q11EdgeS001G026082P08LogP5 * (q11EdgeS001G026082P08LogY ^ 2)) = N3.frac (336521153236823890493213419210179346198666624460923097503641342506478590208888590026170553465739259210989029360503783293489456843281) (86158539366932730825685405804583902085056682040651885555691237942340205802365963791888833409477719025668762739819741987891256809234619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86158539366932730825685405804583902085056682040651885555691237942340205802365963791888833409477719025668762739819741987891256809234619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86158539366932730825685405804583902085056682040651885555691237942340205802365963791888833409477719025668762739819741987891256809234619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (336521153236823890493213419210179346198666624460923097503641342506478590208888590026170553465739259210989029360503783293489456843281 : Int) * 86158539366932730825685405804583902085056682040651885555691237942340205802365963791888833409477719025668762739819741987891256809234619140625 = (336521153236823890493213419210179346198666624460923097503641342506478590208888590026170553465739259210989029360503783293489456843281 : Int) * 86158539366932730825685405804583902085056682040651885555691237942340205802365963791888833409477719025668762739819741987891256809234619140625 := rfl
  have hBridge19 : (q11EdgeS001G026082P08LogP5 * (q11EdgeS001G026082P08LogY ^ 2)) = q11EdgeS001G026082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P08LogY ^ 2) 5 q11EdgeS001G026082P08LogP5 q11EdgeS001G026082P08LogP6 q11EdgeS001G026082P08LogP5_exact hBridge19
def q11EdgeS001G026082P08LogPositive : QI := ⟨((318120811915 : Rat) / 1099511627776), ((318120815481 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082P08LogPositive_exact : logPos q11EdgeS001G026082P08LogArgument q11EdgeS001G026082P08LogK = q11EdgeS001G026082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082P08LogArgument q11EdgeS001G026082P08LogK q11EdgeS001G026082P08LogDown q11EdgeS001G026082P08LogUp q11EdgeS001G026082P08LogY q11EdgeS001G026082P08LogH0 q11EdgeS001G026082P08LogP6 q11EdgeS001G026082P08LogPositive
    q11EdgeS001G026082P08LogDown_exact q11EdgeS001G026082P08LogUp_exact q11EdgeS001G026082P08LogY_exact q11EdgeS001G026082P08LogH0_exact q11EdgeS001G026082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P08LogDown = N3.frac (183554024981) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G026082P08LogUp = N3.frac (734216099925) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082P08LogY = N3.frac (-91323881963) (458431931925) := rfl
  have hBridge7 : q11EdgeS001G026082P08LogH0 = N3.frac (31995248756419252922813328366247120232858919480570072029168112335216523377732962201615653738533763326930100052631243068) (31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125) := rfl
  have hBridge8 : q11EdgeS001G026082P08LogP6 = N3.frac (336521153236823890493213419210179346198666624460923097503641342506478590208888590026170553465739259210989029360503783293489456843281) (86158539366932730825685405804583902085056682040651885555691237942340205802365963791888833409477719025668762739819741987891256809234619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183554024981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183554024980 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458431931925 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458431931924 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91323881963 : Int) * 1 < (0 : Int) * 458431931925 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91323881962 rfl
  have hBridge16 : q11EdgeS001G026082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G026082P08LogY) = N3.frac (91323881963) (458431931925) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91323881963) (458431931925))
  have hInt18 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91323881963 : Int) * (31995248756419252922813328366247120232858919480570072029168112335216523377732962201615653738533763326930100052631243068 : Int) * (14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625 : Int) = (-2921930320808054392463647149602311641434277036675302529942156583984838068995315102634688569910937066758742636358275729507993982484 : Int) * 458431931925 * 31567437674781938644743894188765803674223136209799875872609394519468999676328781924083430950498893745229053497314453125 := rfl
  have hBridge22 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogH0) = N3.frac (-2921930320808054392463647149602311641434277036675302529942156583984838068995315102634688569910937066758742636358275729507993982484) (14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2921930320808054392463647149602311641434277036675302529942156583984838068995315102634688569910937066758742636358275729507993982484 : Int) * (14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625 : Int) = (-5843860641616108784927294299204623282868554073350605059884313167969676137990630205269377139821874133517485272716551459015987964968 : Int) * 1 * 14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogH0)) = N3.frac (-5843860641616108784927294299204623282868554073350605059884313167969676137990630205269377139821874133517485272716551459015987964968) (14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86158539366932730825685405804583902085056682040651885555691237942340205802365963791888833409477719025668762739819741987891256809234619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39497825653819138253934960995273007253607570421026495281689536388701882301580723516980196544741355338179659567940020445764028815873737633228302001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91323881963 : Int) * (336521153236823890493213419210179346198666624460923097503641342506478590208888590026170553465739259210989029360503783293489456843281 : Int) * (39497825653819138253934960995273007253607570421026495281689536388701882301580723516980196544741355338179659567940020445764028815873737633228302001953125 : Int) = (30732418076252340360420660148518055300307543560256989462442881925748505335023189108967498705611552672719422629806588879709562543140776633640603 : Int) * 458431931925 * 86158539366932730825685405804583902085056682040651885555691237942340205802365963791888833409477719025668762739819741987891256809234619140625 := rfl
  have hBridge32 : ((-q11EdgeS001G026082P08LogY) * q11EdgeS001G026082P08LogP6) = N3.frac (30732418076252340360420660148518055300307543560256989462442881925748505335023189108967498705611552672719422629806588879709562543140776633640603) (39497825653819138253934960995273007253607570421026495281689536388701882301580723516980196544741355338179659567940020445764028815873737633228302001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458431931925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91323881963 : Int) * (-91323881963 : Int) * (210159836208487834205625 : Int) = (8340051416791956733369 : Int) * 458431931925 * 458431931925 := rfl
  have hBridge37 : (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) = N3.frac (8340051416791956733369) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G026082P08LogY ^ 2) = (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogY) := pow_two q11EdgeS001G026082P08LogY
  have hBridge39 : (q11EdgeS001G026082P08LogY ^ 2) = N3.frac (8340051416791956733369) (210159836208487834205625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210159836208487834205625 - (8340051416791956733369 : Int) * 1) * (210159836208487834205625 : Int) = (201819784791695877472256 : Int) * 1 * 210159836208487834205625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G026082P08LogY ^ 2)) = N3.frac (201819784791695877472256) (210159836208487834205625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39497825653819138253934960995273007253607570421026495281689536388701882301580723516980196544741355338179659567940020445764028815873737633228302001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210159836208487834205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37930381070937265085456537157535602949391163710136216659242477206333860724582577695606389932835376966413912918246363128110286110720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201819784791695877472256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30732418076252340360420660148518055300307543560256989462442881925748505335023189108967498705611552672719422629806588879709562543140776633640603 : Int) * 210159836208487834205625 * (37930381070937265085456537157535602949391163710136216659242477206333860724582577695606389932835376966413912918246363128110286110720000000000000000000000 : Int) = (30732418076252340360420660148518055300307543560256989462442881925748505335023189108967498705611552672719422629806588879709562543140776633640603 : Int) * 39497825653819138253934960995273007253607570421026495281689536388701882301580723516980196544741355338179659567940020445764028815873737633228302001953125 * (201819784791695877472256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G026082P08LogY) * q11EdgeS001G026082P08LogP6) / ((1 : Rat) - (q11EdgeS001G026082P08LogY ^ 2))) = N3.frac (30732418076252340360420660148518055300307543560256989462442881925748505335023189108967498705611552672719422629806588879709562543140776633640603) (37930381070937265085456537157535602949391163710136216659242477206333860724582577695606389932835376966413912918246363128110286110720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37930381070937265085456537157535602949391163710136216659242477206333860724582577695606389932835376966413912918246363128110286110720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18965190535468632542728268578767801474695581855068108329621238603166930362291288847803194966417688483206956459123181564055143055360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30732418076252340360420660148518055300307543560256989462442881925748505335023189108967498705611552672719422629806588879709562543140776633640603 : Int) * (18965190535468632542728268578767801474695581855068108329621238603166930362291288847803194966417688483206956459123181564055143055360000000000000000000000 : Int) = (30732418076252340360420660148518055300307543560256989462442881925748505335023189108967498705611552672719422629806588879709562543140776633640603 : Int) * 1 * 37930381070937265085456537157535602949391163710136216659242477206333860724582577695606389932835376966413912918246363128110286110720000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G026082P08LogY) * q11EdgeS001G026082P08LogP6) / ((1 : Rat) - (q11EdgeS001G026082P08LogY ^ 2)))) = N3.frac (30732418076252340360420660148518055300307543560256989462442881925748505335023189108967498705611552672719422629806588879709562543140776633640603) (18965190535468632542728268578767801474695581855068108329621238603166930362291288847803194966417688483206956459123181564055143055360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G026082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G026082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G026082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G026082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734216099925 : Int) * 274877906944 - (183554024981 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G026082P08LogUp - q11EdgeS001G026082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734216099924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183554024981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (734216099924 : Int) = (1 : Int) * 1099511627776 * (183554024981 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G026082P08LogUp - q11EdgeS001G026082P08LogDown) / q11EdgeS001G026082P08LogDown) = N3.frac (1) (734216099924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18965190535468632542728268578767801474695581855068108329621238603166930362291288847803194966417688483206956459123181564055143055360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (292063934246216941158015336113024142710311960568048868276167074488770727579285848256169202482832402641387129470496996086449203052544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5843860641616108784927294299204623282868554073350605059884313167969676137990630205269377139821874133517485272716551459015987964968 : Int) * 18965190535468632542728268578767801474695581855068108329621238603166930362291288847803194966417688483206956459123181564055143055360000000000000000000000 - (30732418076252340360420660148518055300307543560256989462442881925748505335023189108967498705611552672719422629806588879709562543140776633640603 : Int) * 14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625) * (292063934246216941158015336113024142710311960568048868276167074488770727579285848256169202482832402641387129470496996086449203052544000000000000000000000 : Int) = (-117940670177641724812723559965216581740221192867371854363233699959421174850362026257006485132071585094059038602408618229005413582503383333152005090058067 : Int) * 14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625 * 18965190535468632542728268578767801474695581855068108329621238603166930362291288847803194966417688483206956459123181564055143055360000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P08LogY) * q11EdgeS001G026082P08LogP6) / ((1 : Rat) - (q11EdgeS001G026082P08LogY ^ 2))))) = N3.frac (-117940670177641724812723559965216581740221192867371854363233699959421174850362026257006485132071585094059038602408618229005413582503383333152005090058067) (292063934246216941158015336113024142710311960568048868276167074488770727579285848256169202482832402641387129470496996086449203052544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G026082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (292063934246216941158015336113024142710311960568048868276167074488770727579285848256169202482832402641387129470496996086449203052544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (292063934246216941158015336113024142710311960568048868276167074488770727579285848256169202482832402641387129470496996086449203052544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-117940670177641724812723559965216581740221192867371854363233699959421174850362026257006485132071585094059038602408618229005413582503383333152005090058067 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 292063934246216941158015336113024142710311960568048868276167074488770727579285848256169202482832402641387129470496996086449203052544000000000000000000000) * (292063934246216941158015336113024142710311960568048868276167074488770727579285848256169202482832402641387129470496996086449203052544000000000000000000000 : Int) = (84502622388368803650224992436710443720787657194159212541454995562195244569170598022020544873442667172798715805946312108226767573010719176877805898948781 : Int) * 292063934246216941158015336113024142710311960568048868276167074488770727579285848256169202482832402641387129470496996086449203052544000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P08LogY) * q11EdgeS001G026082P08LogP6) / ((1 : Rat) - (q11EdgeS001G026082P08LogY ^ 2))))) + ((q11EdgeS001G026082P08LogK : Rat) * L2.lo)) = N3.frac (84502622388368803650224992436710443720787657194159212541454995562195244569170598022020544873442667172798715805946312108226767573010719176877805898948781) (292063934246216941158015336113024142710311960568048868276167074488770727579285848256169202482832402641387129470496996086449203052544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18965190535468632542728268578767801474695581855068108329621238603166930362291288847803194966417688483206956459123181564055143055360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5843860641616108784927294299204623282868554073350605059884313167969676137990630205269377139821874133517485272716551459015987964968 : Int) * 18965190535468632542728268578767801474695581855068108329621238603166930362291288847803194966417688483206956459123181564055143055360000000000000000000000 + (30732418076252340360420660148518055300307543560256989462442881925748505335023189108967498705611552672719422629806588879709562543140776633640603 : Int) * 14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625) * (486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 : Int) = (-196567782051805413440252461440433748609775149363165854512197374193634019228846769897153767626454374935372027137750668718270793479081428340693474623212491 : Int) * 14471521439172313986006759659803688009749375656190979213905519920464680546766603188939585935519546902200653746413042545318603515625 * 18965190535468632542728268578767801474695581855068108329621238603166930362291288847803194966417688483206956459123181564055143055360000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P08LogY) * q11EdgeS001G026082P08LogP6) / ((1 : Rat) - (q11EdgeS001G026082P08LogY ^ 2))))) = N3.frac (-196567782051805413440252461440433748609775149363165854512197374193634019228846769897153767626454374935372027137750668718270793479081428340693474623212491) (486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734216099924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-196567782051805413440252461440433748609775149363165854512197374193634019228846769897153767626454374935372027137750668718270793479081428340693474623212491 : Int) * 734216099924 + (1 : Int) * 486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000) * (486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 : Int) = (-196567782051142429853003310060395962643121400821490538271133280373325325932929198440391634727878323409901754938137976256717045265321428340693474623212491 : Int) * 486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 * 734216099924 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P08LogY) * q11EdgeS001G026082P08LogP6) / ((1 : Rat) - (q11EdgeS001G026082P08LogY ^ 2))))) + ((q11EdgeS001G026082P08LogUp - q11EdgeS001G026082P08LogDown) / q11EdgeS001G026082P08LogDown)) = N3.frac (-196567782051142429853003310060395962643121400821490538271133280373325325932929198440391634727878323409901754938137976256717045265321428340693474623212491) (486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G026082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-196567782051142429853003310060395962643121400821490538271133280373325325932929198440391634727878323409901754938137976256717045265321428340693474623212491 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000) * (486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 : Int) = (140837705558875117585731050499892774693823374841249613474531732096982121213418787148801366493944240115288117746591628309738901876319570836166959030219829 : Int) * 486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P08LogY) * q11EdgeS001G026082P08LogP6) / ((1 : Rat) - (q11EdgeS001G026082P08LogY ^ 2))))) + ((q11EdgeS001G026082P08LogUp - q11EdgeS001G026082P08LogDown) / q11EdgeS001G026082P08LogDown)) + ((q11EdgeS001G026082P08LogK : Rat) * L2.hi)) = N3.frac (140837705558875117585731050499892774693823374841249613474531732096982121213418787148801366493944240115288117746591628309738901876319570836166959030219829) (486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (292063934246216941158015336113024142710311960568048868276167074488770727579285848256169202482832402641387129470496996086449203052544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318120811915 : Int) * 292063934246216941158015336113024142710311960568048868276167074488770727579285848256169202482832402641387129470496996086449203052544000000000000000000000 ≤ (84502622388368803650224992436710443720787657194159212541454995562195244569170598022020544873442667172798715805946312108226767573010719176877805898948781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80337312460992948427928149221205471556302077750379869478122196367491474309141584856721119026651676412720932590753490655835081003575225400549164560941056 rfl
  have hInt115 : (84502622388368803650224992436710443720787657194159212541454995562195244569170598022020544873442667172798715805946312108226767573010719176877805898948781 : Int) * 1099511627776 < ((318120811915 : Int)+1) * 292063934246216941158015336113024142710311960568048868276167074488770727579285848256169202482832402641387129470496996086449203052544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211726621785223992730087186891818671154009882817668998798044878121279253270144263399448083456180726228666196879743505430614122048968774599450835439058943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P08LogY) * q11EdgeS001G026082P08LogP6) / ((1 : Rat) - (q11EdgeS001G026082P08LogY ^ 2))))) + ((q11EdgeS001G026082P08LogK : Rat) * L2.lo))) = N3.frac (318120811915) 1099511627776 := root129_rdn_cert (318120811915 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318120815481 : Int)-1) * 486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 < (140837705558875117585731050499892774693823374841249613474531732096982121213418787148801366493944240115288117746591628309738901876319570836166959030219829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103063629892193461714340337179728382897984753804255235494811392076530279831456009883303114996870204234705992256068427797201010404470535824906558902370303 rfl
  have hInt119 : (140837705558875117585731050499892774693823374841249613474531732096982121213418787148801366493944240115288117746591628309738901876319570836166959030219829 : Int) * 1099511627776 ≤ (318120815481 : Int) * 486773223743694901930025560188373571183853267613414780460278457481284545965476413760282004138054004402311882450828326810748671754240000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383709593851501440215685223008645188285868513809159544965467065404754266134020403876978889141183800167605890194759899013547661349769464175093441097629696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P08LogY) * q11EdgeS001G026082P08LogP6) / ((1 : Rat) - (q11EdgeS001G026082P08LogY ^ 2))))) + ((q11EdgeS001G026082P08LogUp - q11EdgeS001G026082P08LogDown) / q11EdgeS001G026082P08LogDown)) + ((q11EdgeS001G026082P08LogK : Rat) * L2.hi))) = N3.frac (318120815481) 1099511627776 := root129_rup_cert (318120815481 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G026082P08LogPositive.lo = N3.frac (318120811915) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G026082P08LogPositive.hi = N3.frac (318120815481) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318120811915 : Int) * 1099511627776 = (318120811915 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P08LogY) * q11EdgeS001G026082P08LogP6) / ((1 : Rat) - (q11EdgeS001G026082P08LogY ^ 2))))) + ((q11EdgeS001G026082P08LogK : Rat) * L2.lo))) = q11EdgeS001G026082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318120815481 : Int) * 1099511627776 = (318120815481 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G026082P08LogY * q11EdgeS001G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P08LogY) * q11EdgeS001G026082P08LogP6) / ((1 : Rat) - (q11EdgeS001G026082P08LogY ^ 2))))) + ((q11EdgeS001G026082P08LogUp - q11EdgeS001G026082P08LogDown) / q11EdgeS001G026082P08LogDown)) + ((q11EdgeS001G026082P08LogK : Rat) * L2.hi))) = q11EdgeS001G026082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G026082P08LogValue : QI := ⟨((318120811915 : Rat) / 1099511627776), ((318120815481 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082P08LogValue_exact : logI q11EdgeS001G026082P08LogArgument = q11EdgeS001G026082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082P08LogArgument q11EdgeS001G026082P08LogK q11EdgeS001G026082P08LogPositive q11EdgeS001G026082P08LogValue q11EdgeS001G026082P08LogK_exact q11EdgeS001G026082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P08LogArgument = N3.frac (33562530082018656678436025013168463739517361) (25130470502197057979084271764086584025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt7 : (0 : Int) * 25130470502197057979084271764086584025000000 < (33562530082018656678436025013168463739517361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33562530082018656678436025013168463739517360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P08LogPositive.lo = N3.frac (318120811915) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G026082P08LogPositive.hi = N3.frac (318120815481) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G026082P08LogValue.lo = N3.frac (318120811915) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G026082P08LogValue.hi = N3.frac (318120815481) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318120811915 : Int) * 1099511627776 = (318120811915 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G026082P08LogPositive.lo = q11EdgeS001G026082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318120815481 : Int) * 1099511627776 = (318120815481 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G026082P08LogPositive.hi = q11EdgeS001G026082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082P08AtanMagnitude : Rat := ((5763755293266498172231 : Rat) / 584512618650000000000)
def q11EdgeS001G026082P08AtanReduced : Rat := ((584512618650000000000 : Rat) / 5763755293266498172231)
def q11EdgeS001G026082P08AtanRatio : Rat := ((584512618650000000000 : Rat) / 5763755293266498172231)
def q11EdgeS001G026082P08AtanDown : Rat := ((217780115 : Rat) / 2147483648)
def q11EdgeS001G026082P08AtanUp : Rat := ((111503418881 : Rat) / 1099511627776)
def q11EdgeS001G026082P08AtanIndex : Nat := 0
theorem q11EdgeS001G026082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082P08AtanArgument = q11EdgeS001G026082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082P08AtanArgument = N3.frac (5763755293266498172231) (584512618650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (0 : Int) * 584512618650000000000 ≤ (5763755293266498172231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5763755293266498172231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082P08AtanMagnitude = N3.frac (5763755293266498172231) (584512618650000000000) := rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5763755293266498172231 : Int) * 584512618650000000000 = (5763755293266498172231 : Int) * 584512618650000000000 := rfl
  have hBridge11 : q11EdgeS001G026082P08AtanArgument = q11EdgeS001G026082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082P08AtanMagnitude = q11EdgeS001G026082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G026082P08AtanMagnitude = N3.frac (5763755293266498172231) (584512618650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (1 : Int) * 584512618650000000000 < (5763755293266498172231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5179242674616498172230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5763755293266498172231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5763755293266498172231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 584512618650000000000 * (5763755293266498172231 : Int) = (584512618650000000000 : Int) * 1 * (5763755293266498172231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082P08AtanMagnitude) = N3.frac (584512618650000000000) (5763755293266498172231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082P08AtanReduced = N3.frac (584512618650000000000) (5763755293266498172231) := rfl
  have hInt14 : (5763755293266498172231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5763755293266498172231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (584512618650000000000 : Int) * 5763755293266498172231 = (584512618650000000000 : Int) * 5763755293266498172231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082P08AtanMagnitude) = q11EdgeS001G026082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082P08AtanIndex_exact : atIdx q11EdgeS001G026082P08AtanReduced = q11EdgeS001G026082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G026082P08AtanReduced = N3.frac (584512618650000000000) (5763755293266498172231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5763755293266498172231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5763755293266498172230 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (584512618650000000000 : Int) * 8 < (1 : Int) * 5763755293266498172231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087654344066498172230 rfl
  have hBridge13 : q11EdgeS001G026082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082P08AtanIndex]
theorem q11EdgeS001G026082P08AtanRatio_exact : (q11EdgeS001G026082P08AtanReduced - (q11EdgeS001G026082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082P08AtanReduced * ((q11EdgeS001G026082P08AtanIndex : Rat) / 4)) = q11EdgeS001G026082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G026082P08AtanReduced = N3.frac (584512618650000000000) (5763755293266498172231) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5763755293266498172231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5763755293266498172231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((584512618650000000000 : Int) * 1 - (0 : Int) * 5763755293266498172231) * (5763755293266498172231 : Int) = (584512618650000000000 : Int) * 5763755293266498172231 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082P08AtanReduced - ((q11EdgeS001G026082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (584512618650000000000) (5763755293266498172231) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5763755293266498172231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (584512618650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5763755293266498172231 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082P08AtanReduced * ((q11EdgeS001G026082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082P08AtanReduced * ((q11EdgeS001G026082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5763755293266498172231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5763755293266498172231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (584512618650000000000 : Int) * 1 * (5763755293266498172231 : Int) = (584512618650000000000 : Int) * 5763755293266498172231 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P08AtanReduced - ((q11EdgeS001G026082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P08AtanReduced * ((q11EdgeS001G026082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (584512618650000000000) (5763755293266498172231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082P08AtanRatio = N3.frac (584512618650000000000) (5763755293266498172231) := rfl
  have hInt35 : (5763755293266498172231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5763755293266498172231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (584512618650000000000 : Int) * 5763755293266498172231 = (584512618650000000000 : Int) * 5763755293266498172231 := rfl
  have hBridge38 : ((q11EdgeS001G026082P08AtanReduced - ((q11EdgeS001G026082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P08AtanReduced * ((q11EdgeS001G026082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082P08AtanDown_exact : rdn q11EdgeS001G026082P08AtanRatio = q11EdgeS001G026082P08AtanDown := by
  have hBridge1 : q11EdgeS001G026082P08AtanRatio = N3.frac (584512618650000000000) (5763755293266498172231) := rfl
  have hInt2 : 0 < (5763755293266498172231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111503418880 : Int) * 5763755293266498172231 ≤ (584512618650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 562246453372422878720 rfl
  have hInt4 : (584512618650000000000 : Int) * 1099511627776 < ((111503418880 : Int)+1) * 5763755293266498172231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5201508839894075293510 rfl
  have hBridge5 : (rdn q11EdgeS001G026082P08AtanRatio) = N3.frac (111503418880) 1099511627776 := root129_rdn_cert (111503418880 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111503418880 : Int) * 2147483648 = (217780115 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082P08AtanRatio) = q11EdgeS001G026082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082P08AtanUp_exact : rup q11EdgeS001G026082P08AtanRatio = q11EdgeS001G026082P08AtanUp := by
  have hBridge1 : q11EdgeS001G026082P08AtanRatio = N3.frac (584512618650000000000) (5763755293266498172231) := rfl
  have hInt2 : 0 < (5763755293266498172231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111503418881 : Int)-1) * 5763755293266498172231 < (584512618650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562246453372422878719 rfl
  have hInt4 : (584512618650000000000 : Int) * 1099511627776 ≤ (111503418881 : Int) * 5763755293266498172231 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5201508839894075293511 rfl
  have hBridge5 : (rup q11EdgeS001G026082P08AtanRatio) = N3.frac (111503418881) 1099511627776 := root129_rup_cert (111503418881 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P08AtanUp = N3.frac (111503418881) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111503418881 : Int) * 1099511627776 = (111503418881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082P08AtanRatio) = q11EdgeS001G026082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082P08AtanH0 : Rat := ((205802967291135275094233979056418957930359828889451131626465286491079014530177694652234482075951 : Rat) / (99 * 2 ^ 310))
def q11EdgeS001G026082P08AtanH1 : Rat := ((14834890737088712730114933856958581137104678596176597879868509069779878848553 : Rat) / (99 * 2 ^ 248))
def q11EdgeS001G026082P08AtanH2 : Rat := ((9639129002127663852098331059999926664635825024529570078011 : Rat) / (495 * 2 ^ 186))
def q11EdgeS001G026082P08AtanH3 : Rat := ((2088797121739869503795630536396232006959 : Rat) / (693 * 2 ^ 124))
def q11EdgeS001G026082P08AtanH4 : Rat := ((50301692596296547919 : Rat) / 456556915824311402496)
def q11EdgeS001G026082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P08AtanP1 : Rat := ((47428178489413225 : Rat) / 4611686018427387904)
def q11EdgeS001G026082P08AtanP2 : Rat := ((2249432114823639341233404804900625 : Rat) / (1 * 2 ^ 124))
def q11EdgeS001G026082P08AtanP3 : Rat := ((106686467841673831018228298862798238108160685765625 : Rat) / (1 * 2 ^ 186))
def q11EdgeS001G026082P08AtanP4 : Rat := ((5059944839199950565726832039838137947786146493926948820016125390625 : Rat) / (1 * 2 ^ 248))
def q11EdgeS001G026082P08AtanP5 : Rat := ((239983966980160555097447115574489635426667632868942813547845694310918510680166015625 : Rat) / (1 * 2 ^ 310))
def q11EdgeS001G026082P08AtanP6 : Rat := ((11382002420532504503794417431085248788429798641786527638273341825336683523104595882790274492431640625 : Rat) / (1 * 2 ^ 372))
theorem q11EdgeS001G026082P08AtanH6_exact : hsum (-q11EdgeS001G026082P08AtanDown ^ 2) 6 0 = q11EdgeS001G026082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge8 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (-47428178489413225) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47428178489413225) (4611686018427387904))
  have hBridge10 : q11EdgeS001G026082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082P08AtanH5_exact : hsum (-q11EdgeS001G026082P08AtanDown ^ 2) 5 1 = q11EdgeS001G026082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge8 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (-47428178489413225) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47428178489413225) (4611686018427387904))
  have hBridge10 : q11EdgeS001G026082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-47428178489413225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4611686018427387904 * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH6)) = q11EdgeS001G026082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P08AtanDown ^ 2) 5 0 q11EdgeS001G026082P08AtanH6 q11EdgeS001G026082P08AtanH5 q11EdgeS001G026082P08AtanH6_exact hBridge33
theorem q11EdgeS001G026082P08AtanH4_exact : hsum (-q11EdgeS001G026082P08AtanDown ^ 2) 4 2 = q11EdgeS001G026082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge8 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (-47428178489413225) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47428178489413225) (4611686018427387904))
  have hBridge10 : q11EdgeS001G026082P08AtanH4 = N3.frac (50301692596296547919) (456556915824311402496) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50728546202701266944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-47428178489413225 : Int) * (1 : Int) * (50728546202701266944 : Int) = (-47428178489413225 : Int) * 4611686018427387904 * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH5) = N3.frac (-47428178489413225) (50728546202701266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50728546202701266944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (456556915824311402496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 50728546202701266944 + (-47428178489413225 : Int) * 9) * (456556915824311402496 : Int) = (50301692596296547919 : Int) * 9 * 50728546202701266944 := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH5)) = N3.frac (50301692596296547919) (456556915824311402496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (456556915824311402496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (456556915824311402496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (50301692596296547919 : Int) * 456556915824311402496 = (50301692596296547919 : Int) * 456556915824311402496 := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH5)) = q11EdgeS001G026082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P08AtanDown ^ 2) 4 1 q11EdgeS001G026082P08AtanH5 q11EdgeS001G026082P08AtanH4 q11EdgeS001G026082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0e3117a4f9ee82a3 : q11EdgeS001G026082P08AtanH3 = N3.frac (2088797121739869503795630536396232006959) (((693 * 2 ^ 124 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P08AtanH3_exact : hsum (-q11EdgeS001G026082P08AtanDown ^ 2) 3 3 = q11EdgeS001G026082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge8 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (-47428178489413225) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47428178489413225) (4611686018427387904))
  have hBridge10 : q11EdgeS001G026082P08AtanH3 = N3.frac (2088797121739869503795630536396232006959) (((693 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_0e3117a4f9ee82a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P08AtanH4 = N3.frac (50301692596296547919) (456556915824311402496) := rfl
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (456556915824311402496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((99 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-47428178489413225 : Int) * (50301692596296547919 : Int) * (((99 * 2 ^ 124 : Nat) : Int) : Int) = (-2385717654776748411999978155404828775 : Int) * 4611686018427387904 * 456556915824311402496 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH4) = N3.frac (-2385717654776748411999978155404828775) (((99 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 124 : Nat) : Int) + (-2385717654776748411999978155404828775 : Int) * 7) * (((693 * 2 ^ 124 : Nat) : Int) : Int) = (2088797121739869503795630536396232006959 : Int) * 7 * ((99 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH4)) = N3.frac (2088797121739869503795630536396232006959) (((693 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2088797121739869503795630536396232006959 : Int) * ((693 * 2 ^ 124 : Nat) : Int) = (2088797121739869503795630536396232006959 : Int) * ((693 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH4)) = q11EdgeS001G026082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P08AtanDown ^ 2) 3 2 q11EdgeS001G026082P08AtanH4 q11EdgeS001G026082P08AtanH3 q11EdgeS001G026082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f94179a54c215269 : q11EdgeS001G026082P08AtanH2 = N3.frac (9639129002127663852098331059999926664635825024529570078011) (((495 * 2 ^ 186 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P08AtanH2_exact : hsum (-q11EdgeS001G026082P08AtanDown ^ 2) 2 4 = q11EdgeS001G026082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge8 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (-47428178489413225) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47428178489413225) (4611686018427387904))
  have hBridge10 : q11EdgeS001G026082P08AtanH2 = N3.frac (9639129002127663852098331059999926664635825024529570078011) (((495 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_f94179a54c215269
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P08AtanH3 = N3.frac (2088797121739869503795630536396232006959) (((693 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_0e3117a4f9ee82a3
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((693 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-47428178489413225 : Int) * (2088797121739869503795630536396232006959 : Int) * (((99 * 2 ^ 186 : Nat) : Int) : Int) = (-14152548959721590892031140804886464554501210725146661825 : Int) * 4611686018427387904 * ((693 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH3) = N3.frac (-14152548959721590892031140804886464554501210725146661825) (((99 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 186 : Nat) : Int) + (-14152548959721590892031140804886464554501210725146661825 : Int) * 5) * (((495 * 2 ^ 186 : Nat) : Int) : Int) = (9639129002127663852098331059999926664635825024529570078011 : Int) * 5 * ((99 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH3)) = N3.frac (9639129002127663852098331059999926664635825024529570078011) (((495 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (9639129002127663852098331059999926664635825024529570078011 : Int) * ((495 * 2 ^ 186 : Nat) : Int) = (9639129002127663852098331059999926664635825024529570078011 : Int) * ((495 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH3)) = q11EdgeS001G026082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P08AtanDown ^ 2) 2 3 q11EdgeS001G026082P08AtanH3 q11EdgeS001G026082P08AtanH2 q11EdgeS001G026082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7e50be70a79a5ff3 : q11EdgeS001G026082P08AtanH1 = N3.frac (14834890737088712730114933856958581137104678596176597879868509069779878848553) (((99 * 2 ^ 248 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P08AtanH1_exact : hsum (-q11EdgeS001G026082P08AtanDown ^ 2) 1 5 = q11EdgeS001G026082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge8 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (-47428178489413225) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47428178489413225) (4611686018427387904))
  have hBridge10 : q11EdgeS001G026082P08AtanH1 = N3.frac (14834890737088712730114933856958581137104678596176597879868509069779878848553) (((99 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_7e50be70a79a5ff3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P08AtanH2 = N3.frac (9639129002127663852098331059999926664635825024529570078011) (((495 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_f94179a54c215269
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((495 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-47428178489413225 : Int) * (9639129002127663852098331059999926664635825024529570078011 : Int) * (((99 * 2 ^ 248 : Nat) : Int) : Int) = (-91433266159078086204763429317594484605905364628631078342820118740173019095 : Int) * 4611686018427387904 * ((495 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH2) = N3.frac (-91433266159078086204763429317594484605905364628631078342820118740173019095) (((99 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 248 : Nat) : Int) + (-91433266159078086204763429317594484605905364628631078342820118740173019095 : Int) * 3) * (((99 * 2 ^ 248 : Nat) : Int) : Int) = (14834890737088712730114933856958581137104678596176597879868509069779878848553 : Int) * 3 * ((99 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH2)) = N3.frac (14834890737088712730114933856958581137104678596176597879868509069779878848553) (((99 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (14834890737088712730114933856958581137104678596176597879868509069779878848553 : Int) * ((99 * 2 ^ 248 : Nat) : Int) = (14834890737088712730114933856958581137104678596176597879868509069779878848553 : Int) * ((99 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH2)) = q11EdgeS001G026082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P08AtanDown ^ 2) 1 4 q11EdgeS001G026082P08AtanH2 q11EdgeS001G026082P08AtanH1 q11EdgeS001G026082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f6101ef501615c4 : q11EdgeS001G026082P08AtanH0 = N3.frac (205802967291135275094233979056418957930359828889451131626465286491079014530177694652234482075951) (((99 * 2 ^ 310 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P08AtanH0_exact : hsum (-q11EdgeS001G026082P08AtanDown ^ 2) 0 6 = q11EdgeS001G026082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge8 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (-47428178489413225) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47428178489413225) (4611686018427387904))
  have hBridge10 : q11EdgeS001G026082P08AtanH0 = N3.frac (205802967291135275094233979056418957930359828889451131626465286491079014530177694652234482075951) (((99 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_2f6101ef501615c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P08AtanH1 = N3.frac (14834890737088712730114933856958581137104678596176597879868509069779878848553) (((99 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_7e50be70a79a5ff3
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((99 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-47428178489413225 : Int) * (14834890737088712730114933856958581137104678596176597879868509069779878848553 : Int) * (((99 * 2 ^ 310 : Nat) : Int) : Int) = (-703591845749586387315971051770162524393830986826821718024087702670744114630327273813610313425 : Int) * 4611686018427387904 * ((99 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH1) = N3.frac (-703591845749586387315971051770162524393830986826821718024087702670744114630327273813610313425) (((99 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 310 : Nat) : Int) + (-703591845749586387315971051770162524393830986826821718024087702670744114630327273813610313425 : Int) * 1) * (((99 * 2 ^ 310 : Nat) : Int) : Int) = (205802967291135275094233979056418957930359828889451131626465286491079014530177694652234482075951 : Int) * 1 * ((99 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH1)) = N3.frac (205802967291135275094233979056418957930359828889451131626465286491079014530177694652234482075951) (((99 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205802967291135275094233979056418957930359828889451131626465286491079014530177694652234482075951 : Int) * ((99 * 2 ^ 310 : Nat) : Int) = (205802967291135275094233979056418957930359828889451131626465286491079014530177694652234482075951 : Int) * ((99 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P08AtanDown ^ 2)) * q11EdgeS001G026082P08AtanH1)) = q11EdgeS001G026082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P08AtanDown ^ 2) 0 5 q11EdgeS001G026082P08AtanH1 q11EdgeS001G026082P08AtanH0 q11EdgeS001G026082P08AtanH1_exact hBridge33
theorem q11EdgeS001G026082P08AtanP0_exact : (q11EdgeS001G026082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G026082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082P08AtanP1_exact : (q11EdgeS001G026082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G026082P08AtanP1 = N3.frac (47428178489413225) (4611686018427387904) := rfl
  have hBridge2 : q11EdgeS001G026082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge10 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (47428178489413225 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 1 * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS001G026082P08AtanP0 * (q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47428178489413225 : Int) * 4611686018427387904 = (47428178489413225 : Int) * 4611686018427387904 := rfl
  have hBridge19 : (q11EdgeS001G026082P08AtanP0 * (q11EdgeS001G026082P08AtanDown ^ 2)) = q11EdgeS001G026082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P08AtanDown ^ 2) 0 q11EdgeS001G026082P08AtanP0 q11EdgeS001G026082P08AtanP1 q11EdgeS001G026082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_891333892d76c7c9 : q11EdgeS001G026082P08AtanP2 = N3.frac (2249432114823639341233404804900625) (((1 * 2 ^ 124 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P08AtanP2_exact : (q11EdgeS001G026082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G026082P08AtanP2 = N3.frac (2249432114823639341233404804900625) (((1 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_891333892d76c7c9
  have hBridge2 : q11EdgeS001G026082P08AtanP1 = N3.frac (47428178489413225) (4611686018427387904) := rfl
  have hBridge3 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge10 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47428178489413225 : Int) * (47428178489413225 : Int) * (((1 * 2 ^ 124 : Nat) : Int) : Int) = (2249432114823639341233404804900625 : Int) * 4611686018427387904 * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS001G026082P08AtanP1 * (q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (2249432114823639341233404804900625) (((1 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2249432114823639341233404804900625 : Int) * ((1 * 2 ^ 124 : Nat) : Int) = (2249432114823639341233404804900625 : Int) * ((1 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P08AtanP1 * (q11EdgeS001G026082P08AtanDown ^ 2)) = q11EdgeS001G026082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P08AtanDown ^ 2) 1 q11EdgeS001G026082P08AtanP1 q11EdgeS001G026082P08AtanP2 q11EdgeS001G026082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ba4c14f7cbfafcdc : q11EdgeS001G026082P08AtanP3 = N3.frac (106686467841673831018228298862798238108160685765625) (((1 * 2 ^ 186 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P08AtanP3_exact : (q11EdgeS001G026082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G026082P08AtanP3 = N3.frac (106686467841673831018228298862798238108160685765625) (((1 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_ba4c14f7cbfafcdc
  have hBridge2 : q11EdgeS001G026082P08AtanP2 = N3.frac (2249432114823639341233404804900625) (((1 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_891333892d76c7c9
  have hBridge3 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge10 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2249432114823639341233404804900625 : Int) * (47428178489413225 : Int) * (((1 * 2 ^ 186 : Nat) : Int) : Int) = (106686467841673831018228298862798238108160685765625 : Int) * ((1 * 2 ^ 124 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS001G026082P08AtanP2 * (q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (106686467841673831018228298862798238108160685765625) (((1 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106686467841673831018228298862798238108160685765625 : Int) * ((1 * 2 ^ 186 : Nat) : Int) = (106686467841673831018228298862798238108160685765625 : Int) * ((1 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P08AtanP2 * (q11EdgeS001G026082P08AtanDown ^ 2)) = q11EdgeS001G026082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P08AtanDown ^ 2) 2 q11EdgeS001G026082P08AtanP2 q11EdgeS001G026082P08AtanP3 q11EdgeS001G026082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1c81c8ed102ed508 : q11EdgeS001G026082P08AtanP4 = N3.frac (5059944839199950565726832039838137947786146493926948820016125390625) (((1 * 2 ^ 248 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P08AtanP4_exact : (q11EdgeS001G026082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G026082P08AtanP4 = N3.frac (5059944839199950565726832039838137947786146493926948820016125390625) (((1 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_1c81c8ed102ed508
  have hBridge2 : q11EdgeS001G026082P08AtanP3 = N3.frac (106686467841673831018228298862798238108160685765625) (((1 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_ba4c14f7cbfafcdc
  have hBridge3 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge10 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106686467841673831018228298862798238108160685765625 : Int) * (47428178489413225 : Int) * (((1 * 2 ^ 248 : Nat) : Int) : Int) = (5059944839199950565726832039838137947786146493926948820016125390625 : Int) * ((1 * 2 ^ 186 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS001G026082P08AtanP3 * (q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (5059944839199950565726832039838137947786146493926948820016125390625) (((1 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5059944839199950565726832039838137947786146493926948820016125390625 : Int) * ((1 * 2 ^ 248 : Nat) : Int) = (5059944839199950565726832039838137947786146493926948820016125390625 : Int) * ((1 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P08AtanP3 * (q11EdgeS001G026082P08AtanDown ^ 2)) = q11EdgeS001G026082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P08AtanDown ^ 2) 3 q11EdgeS001G026082P08AtanP3 q11EdgeS001G026082P08AtanP4 q11EdgeS001G026082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5d857f5bb11180c7 : q11EdgeS001G026082P08AtanP5 = N3.frac (239983966980160555097447115574489635426667632868942813547845694310918510680166015625) (((1 * 2 ^ 310 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P08AtanP5_exact : (q11EdgeS001G026082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G026082P08AtanP5 = N3.frac (239983966980160555097447115574489635426667632868942813547845694310918510680166015625) (((1 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_5d857f5bb11180c7
  have hBridge2 : q11EdgeS001G026082P08AtanP4 = N3.frac (5059944839199950565726832039838137947786146493926948820016125390625) (((1 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_1c81c8ed102ed508
  have hBridge3 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge10 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5059944839199950565726832039838137947786146493926948820016125390625 : Int) * (47428178489413225 : Int) * (((1 * 2 ^ 310 : Nat) : Int) : Int) = (239983966980160555097447115574489635426667632868942813547845694310918510680166015625 : Int) * ((1 * 2 ^ 248 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS001G026082P08AtanP4 * (q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (239983966980160555097447115574489635426667632868942813547845694310918510680166015625) (((1 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239983966980160555097447115574489635426667632868942813547845694310918510680166015625 : Int) * ((1 * 2 ^ 310 : Nat) : Int) = (239983966980160555097447115574489635426667632868942813547845694310918510680166015625 : Int) * ((1 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P08AtanP4 * (q11EdgeS001G026082P08AtanDown ^ 2)) = q11EdgeS001G026082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P08AtanDown ^ 2) 4 q11EdgeS001G026082P08AtanP4 q11EdgeS001G026082P08AtanP5 q11EdgeS001G026082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f11ca1d14993dab5 : q11EdgeS001G026082P08AtanP6 = N3.frac (11382002420532504503794417431085248788429798641786527638273341825336683523104595882790274492431640625) (((1 * 2 ^ 372 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P08AtanP6_exact : (q11EdgeS001G026082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G026082P08AtanP6 = N3.frac (11382002420532504503794417431085248788429798641786527638273341825336683523104595882790274492431640625) (((1 * 2 ^ 372 : Nat) : Int)) := root158SharedFracBridge_f11ca1d14993dab5
  have hBridge2 : q11EdgeS001G026082P08AtanP5 = N3.frac (239983966980160555097447115574489635426667632868942813547845694310918510680166015625) (((1 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_5d857f5bb11180c7
  have hBridge3 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (217780115 : Int) * (217780115 : Int) * (4611686018427387904 : Int) = (47428178489413225 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) = N3.frac (47428178489413225) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P08AtanDown ^ 2) = (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanDown) := pow_two q11EdgeS001G026082P08AtanDown
  have hBridge10 : (q11EdgeS001G026082P08AtanDown ^ 2) = N3.frac (47428178489413225) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (239983966980160555097447115574489635426667632868942813547845694310918510680166015625 : Int) * (47428178489413225 : Int) * (((1 * 2 ^ 372 : Nat) : Int) : Int) = (11382002420532504503794417431085248788429798641786527638273341825336683523104595882790274492431640625 : Int) * ((1 * 2 ^ 310 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS001G026082P08AtanP5 * (q11EdgeS001G026082P08AtanDown ^ 2)) = N3.frac (11382002420532504503794417431085248788429798641786527638273341825336683523104595882790274492431640625) (((1 * 2 ^ 372 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11382002420532504503794417431085248788429798641786527638273341825336683523104595882790274492431640625 : Int) * ((1 * 2 ^ 372 : Nat) : Int) = (11382002420532504503794417431085248788429798641786527638273341825336683523104595882790274492431640625 : Int) * ((1 * 2 ^ 372 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P08AtanP5 * (q11EdgeS001G026082P08AtanDown ^ 2)) = q11EdgeS001G026082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P08AtanDown ^ 2) 5 q11EdgeS001G026082P08AtanP5 q11EdgeS001G026082P08AtanP6 q11EdgeS001G026082P08AtanP5_exact hBridge19
def q11EdgeS001G026082P08AtanSeries : QI := ⟨((2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855 : Rat) / (1287 * 2 ^ 403)), ((2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001 : Rat) / (1287 * 2 ^ 403))⟩
def q11EdgeS001G026082P08AtanShifted : QI := ⟨((2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855 : Rat) / (1287 * 2 ^ 403)), ((2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001 : Rat) / (1287 * 2 ^ 403))⟩
def q11EdgeS001G026082P08AtanPositive : QI := ⟨((3726528687257672450666751420822509858761793471178786331288278901754962880558336819295266270907272057628069030094525569325714035848797206983 : Rat) / (122737884521484375 * 2 ^ 403)), ((3726528687260025297935504113272298416855875415026409465286496014118297959364897419776477537642054179563138371807440859214712667830947956281 : Rat) / (122737884521484375 * 2 ^ 403))⟩
def q11EdgeS001G026082P08AtanValue : QI := ⟨((403996328101 : Rat) / 274877906944), ((807992656203 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_50a3bacf32c58973 : q11EdgeS001G026082P08AtanSeries.lo = N3.frac (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855) (((1287 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ccddc1e1ed677174 : q11EdgeS001G026082P08AtanSeries.hi = N3.frac (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001) (((1287 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P08AtanSeries_exact : atser q11EdgeS001G026082P08AtanRatio = q11EdgeS001G026082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082P08AtanRatio q11EdgeS001G026082P08AtanDown q11EdgeS001G026082P08AtanUp q11EdgeS001G026082P08AtanH0 q11EdgeS001G026082P08AtanP6 q11EdgeS001G026082P08AtanSeries
    q11EdgeS001G026082P08AtanDown_exact q11EdgeS001G026082P08AtanUp_exact q11EdgeS001G026082P08AtanH0_exact q11EdgeS001G026082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P08AtanDown = N3.frac (217780115) (2147483648) := rfl
  have hBridge5 : q11EdgeS001G026082P08AtanUp = N3.frac (111503418881) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082P08AtanH0 = N3.frac (205802967291135275094233979056418957930359828889451131626465286491079014530177694652234482075951) (((99 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_2f6101ef501615c4
  have hBridge7 : q11EdgeS001G026082P08AtanP6 = N3.frac (11382002420532504503794417431085248788429798641786527638273341825336683523104595882790274492431640625) (((1 * 2 ^ 372 : Nat) : Int)) := root158SharedFracBridge_f11ca1d14993dab5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (2147483648 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147483647 rfl
  have hInt10 : (0 : Int) * 2147483648 ≤ (217780115 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217780115 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (217780115 : Int) * (205802967291135275094233979056418957930359828889451131626465286491079014530177694652234482075951 : Int) * (((99 * 2 ^ 341 : Nat) : Int) : Int) = (44819793884004678690578911795814512146253925526924989732491747135535134258468769311798510513466047514365 : Int) * 2147483648 * ((99 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanH0) = N3.frac (44819793884004678690578911795814512146253925526924989732491747135535134258468769311798510513466047514365) (((99 * 2 ^ 341 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (217780115 : Int) * (11382002420532504503794417431085248788429798641786527638273341825336683523104595882790274492431640625 : Int) * (((1 * 2 ^ 403 : Nat) : Int) : Int) = (2478773796073847192074366164499750055947852217635113794513846784156132851380324048382592499843329324951171875 : Int) * 2147483648 * ((1 * 2 ^ 372 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanP6) = N3.frac (2478773796073847192074366164499750055947852217635113794513846784156132851380324048382592499843329324951171875) (((1 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2478773796073847192074366164499750055947852217635113794513846784156132851380324048382592499843329324951171875 : Int) * 1 * (((13 * 2 ^ 403 : Nat) : Int) : Int) = (2478773796073847192074366164499750055947852217635113794513846784156132851380324048382592499843329324951171875 : Int) * ((1 * 2 ^ 403 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanP6) / (13 : Rat)) = N3.frac (2478773796073847192074366164499750055947852217635113794513846784156132851380324048382592499843329324951171875) (((13 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((44819793884004678690578911795814512146253925526924989732491747135535134258468769311798510513466047514365 : Int) * ((13 * 2 ^ 403 : Nat) : Int) - (2478773796073847192074366164499750055947852217635113794513846784156132851380324048382592499843329324951171875 : Int) * ((99 * 2 ^ 341 : Nat) : Int)) * (((1287 * 2 ^ 403 : Nat) : Int) : Int) = (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855 : Int) * ((99 * 2 ^ 341 : Nat) : Int) * ((13 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanH0) - ((q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanP6) / (13 : Rat))) = N3.frac (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855) (((1287 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((44819793884004678690578911795814512146253925526924989732491747135535134258468769311798510513466047514365 : Int) * ((13 * 2 ^ 403 : Nat) : Int) + (2478773796073847192074366164499750055947852217635113794513846784156132851380324048382592499843329324951171875 : Int) * ((99 * 2 ^ 341 : Nat) : Int)) * (((1287 * 2 ^ 403 : Nat) : Int) : Int) = (2687032618447847866892198540752264911440283191993881274138600003665948146301770081313951706220273855596592741724855440148105 : Int) * ((99 * 2 ^ 341 : Nat) : Int) * ((13 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanH0) + ((q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanP6) / (13 : Rat))) = N3.frac (2687032618447847866892198540752264911440283191993881274138600003665948146301770081313951706220273855596592741724855440148105) (((1287 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((111503418881 : Int) * 2147483648 - (217780115 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 2147483648 := rfl
  have hBridge43 : (q11EdgeS001G026082P08AtanUp - q11EdgeS001G026082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((2687032618447847866892198540752264911440283191993881274138600003665948146301770081313951706220273855596592741724855440148105 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 403 : Nat) : Int)) * (((1287 * 2 ^ 403 : Nat) : Int) : Int) = (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanH0) + ((q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P08AtanUp - q11EdgeS001G026082P08AtanDown)) = N3.frac (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001) (((1287 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082P08AtanSeries.lo = N3.frac (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855) (((1287 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_50a3bacf32c58973
  have hBridge52 : q11EdgeS001G026082P08AtanSeries.hi = N3.frac (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001) (((1287 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_ccddc1e1ed677174
  have hInt53 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) = (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanH0) - ((q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanP6) / (13 : Rat))) = q11EdgeS001G026082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) = (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanH0) + ((q11EdgeS001G026082P08AtanDown * q11EdgeS001G026082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P08AtanUp - q11EdgeS001G026082P08AtanDown)) = q11EdgeS001G026082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8076069948a24d0a : q11EdgeS001G026082P08AtanShifted.lo = N3.frac (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855) (((1287 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40706cbc5f6f0ece : q11EdgeS001G026082P08AtanShifted.hi = N3.frac (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001) (((1287 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P08AtanShifted_exact : atanS q11EdgeS001G026082P08AtanReduced = q11EdgeS001G026082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082P08AtanReduced q11EdgeS001G026082P08AtanRatio q11EdgeS001G026082P08AtanIndex q11EdgeS001G026082P08AtanSeries q11EdgeS001G026082P08AtanShifted
    q11EdgeS001G026082P08AtanIndex_exact q11EdgeS001G026082P08AtanRatio_exact q11EdgeS001G026082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P08AtanSeries.lo = N3.frac (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855) (((1287 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_50a3bacf32c58973
  have hBridge5 : q11EdgeS001G026082P08AtanSeries.hi = N3.frac (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001) (((1287 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_ccddc1e1ed677174
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) + (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855 : Int) * 1) * (((1287 * 2 ^ 403 : Nat) : Int) : Int) = (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855 : Int) * 1 * ((1287 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082P08AtanSeries.lo) = N3.frac (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855) (((1287 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) + (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001 : Int) * 1) * (((1287 * 2 ^ 403 : Nat) : Int) : Int) = (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001 : Int) * 1 * ((1287 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082P08AtanSeries.hi) = N3.frac (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001) (((1287 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082P08AtanShifted.lo = N3.frac (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855) (((1287 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_8076069948a24d0a
  have hBridge17 : q11EdgeS001G026082P08AtanShifted.hi = N3.frac (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001) (((1287 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_40706cbc5f6f0ece
  have hInt18 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) = (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082P08AtanSeries.lo) = q11EdgeS001G026082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) = (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082P08AtanSeries.hi) = q11EdgeS001G026082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_93cecbac5c174d2f : q11EdgeS001G026082P08AtanPositive.lo = N3.frac (3726528687257672450666751420822509858761793471178786331288278901754962880558336819295266270907272057628069030094525569325714035848797206983) (((122737884521484375 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad28bb7bbcbc802f : q11EdgeS001G026082P08AtanPositive.hi = N3.frac (3726528687260025297935504113272298416855875415026409465286496014118297959364897419776477537642054179563138371807440859214712667830947956281) (((122737884521484375 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS001G026082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P08AtanPositive_exact : atanP q11EdgeS001G026082P08AtanMagnitude = q11EdgeS001G026082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082P08AtanMagnitude q11EdgeS001G026082P08AtanReduced q11EdgeS001G026082P08AtanShifted q11EdgeS001G026082P08AtanPositive
    q11EdgeS001G026082P08AtanReduced_exact q11EdgeS001G026082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P08AtanMagnitude = N3.frac (5763755293266498172231) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (1 : Int) * 584512618650000000000 < (5763755293266498172231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5179242674616498172230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082P08AtanShifted.lo = N3.frac (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855) (((1287 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_8076069948a24d0a
  have hBridge24 : q11EdgeS001G026082P08AtanShifted.hi = N3.frac (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001) (((1287 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_40706cbc5f6f0ece
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) - (2687032618472028461324437927666615003664826206027741301662160065054750414144665705436531714754176100483962320291272242661001 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 403 : Nat) : Int) : Int) = (3726528687257672450666751420822509858761793471178786331288278901754962880558336819295266270907272057628069030094525569325714035848797206983 : Int) * 100000000000000000000 * ((1287 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P08AtanShifted.hi) = N3.frac (3726528687257672450666751420822509858761793471178786331288278901754962880558336819295266270907272057628069030094525569325714035848797206983) (((122737884521484375 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 403 : Nat) : Int) - (2687032618447357069680575919008234186939712241482803599399508251134634404638507167009378402058694102281623762518515108116855 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 403 : Nat) : Int) : Int) = (3726528687260025297935504113272298416855875415026409465286496014118297959364897419776477537642054179563138371807440859214712667830947956281 : Int) * 200000000000000000000 * ((1287 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P08AtanShifted.lo) = N3.frac (3726528687260025297935504113272298416855875415026409465286496014118297959364897419776477537642054179563138371807440859214712667830947956281) (((122737884521484375 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082P08AtanPositive.lo = N3.frac (3726528687257672450666751420822509858761793471178786331288278901754962880558336819295266270907272057628069030094525569325714035848797206983) (((122737884521484375 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_93cecbac5c174d2f
  have hBridge46 : q11EdgeS001G026082P08AtanPositive.hi = N3.frac (3726528687260025297935504113272298416855875415026409465286496014118297959364897419776477537642054179563138371807440859214712667830947956281) (((122737884521484375 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_ad28bb7bbcbc802f
  have hInt47 : (((122737884521484375 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (3726528687257672450666751420822509858761793471178786331288278901754962880558336819295266270907272057628069030094525569325714035848797206983 : Int) * ((122737884521484375 * 2 ^ 403 : Nat) : Int) = (3726528687257672450666751420822509858761793471178786331288278901754962880558336819295266270907272057628069030094525569325714035848797206983 : Int) * ((122737884521484375 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P08AtanShifted.hi) = q11EdgeS001G026082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (3726528687260025297935504113272298416855875415026409465286496014118297959364897419776477537642054179563138371807440859214712667830947956281 : Int) * ((122737884521484375 * 2 ^ 403 : Nat) : Int) = (3726528687260025297935504113272298416855875415026409465286496014118297959364897419776477537642054179563138371807440859214712667830947956281 : Int) * ((122737884521484375 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P08AtanShifted.lo) = q11EdgeS001G026082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082P08AtanValue_exact : atanI q11EdgeS001G026082P08AtanArgument = q11EdgeS001G026082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082P08AtanArgument q11EdgeS001G026082P08AtanMagnitude q11EdgeS001G026082P08AtanPositive q11EdgeS001G026082P08AtanValue
    q11EdgeS001G026082P08AtanMagnitude_exact q11EdgeS001G026082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P08AtanArgument = N3.frac (5763755293266498172231) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (0 : Int) * 584512618650000000000 ≤ (5763755293266498172231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5763755293266498172231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P08AtanPositive.lo = N3.frac (3726528687257672450666751420822509858761793471178786331288278901754962880558336819295266270907272057628069030094525569325714035848797206983) (((122737884521484375 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_93cecbac5c174d2f
  have hBridge10 : q11EdgeS001G026082P08AtanPositive.hi = N3.frac (3726528687260025297935504113272298416855875415026409465286496014118297959364897419776477537642054179563138371807440859214712667830947956281) (((122737884521484375 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_ad28bb7bbcbc802f
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 403) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1615985312404 : Int) * ((122737884521484375 * 2 ^ 403 : Nat) : Int) ≤ (3726528687257672450666751420822509858761793471178786331288278901754962880558336819295266270907272057628069030094525569325714035848797206983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 233077914094220534033901364656020828132609887130874741339060673065507110311797542438498471743013920645592913104360811201434861600723959808 rfl
  have hInt13 : (3726528687257672450666751420822509858761793471178786331288278901754962880558336819295266270907272057628069030094525569325714035848797206983 : Int) * 1099511627776 < ((1615985312404 : Int)+1) * ((122737884521484375 * 2 ^ 403 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2302441184643764203276254865788220720224271334923576751743412007497705085684047960406009561758830400840313598071882798398565138399276040191 rfl
  have hBridge14 : (rdn q11EdgeS001G026082P08AtanPositive.lo) = N3.frac (1615985312404) 1099511627776 := root129_rdn_cert (1615985312404 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 403) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1615985312406 : Int)-1) * ((122737884521484375 * 2 ^ 403 : Nat) : Int) < (3726528687260025297935504113272298416855875415026409465286496014118297959364897419776477537642054179563138371807440859214712667830947956281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 284541745730824413373467791255757512006069236050687544725434831224980177400560831305201803772576485359952870179917406933178599662793261055 rfl
  have hInt17 : (3726528687260025297935504113272298416855875415026409465286496014118297959364897419776477537642054179563138371807440859214712667830947956281 : Int) * 1099511627776 ≤ (1615985312406 : Int) * ((122737884521484375 * 2 ^ 403 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2250977353007160323936688439188484036350811986003763948357037849338232018595284671539306229729267836125953640996326202666821400337206738944 rfl
  have hBridge18 : (rup q11EdgeS001G026082P08AtanPositive.hi) = N3.frac (1615985312406) 1099511627776 := root129_rup_cert (1615985312406 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082P08AtanValue.lo = N3.frac (403996328101) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G026082P08AtanValue.hi = N3.frac (807992656203) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1615985312404 : Int) * 274877906944 = (403996328101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082P08AtanPositive.lo) = q11EdgeS001G026082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1615985312406 : Int) * 549755813888 = (807992656203 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082P08AtanPositive.hi) = q11EdgeS001G026082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082P08 : EV := ⟨⟨((-446433278569 : Rat) / 549755813888), ((-892866555087 : Rat) / 1099511627776)⟩, ⟨((318120811915 : Rat) / 2199023255552), ((318120815481 : Rat) / 2199023255552)⟩, ⟨((403996328101 : Rat) / 274877906944), ((807992656203 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G026082P08AtU_exact : edge q11EdgeS001G026082P08U q11EdgeS001G026082Y = q11EdgeS001G026082P08 := by
  refine q11Edge082_exact q11EdgeS001G026082P08U q11EdgeS001G026082Y q11EdgeS001G026082P08LogArgument q11EdgeS001G026082P08AtanArgument q11EdgeS001G026082P08LogValue q11EdgeS001G026082P08AtanValue q11EdgeS001G026082P08
    q11EdgeS001G026082P08LogArgument_exact q11EdgeS001G026082P08AtanArgument_exact q11EdgeS001G026082P08LogValue_exact q11EdgeS001G026082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P08U = N3.frac (5763755293266498172231) (5013030071942223845000) := rfl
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
  have hInt18 : (0 : Int) * 5013030071942223845000 ≤ (5763755293266498172231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5763755293266498172231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082P08LogValue.lo = N3.frac (318120811915) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G026082P08LogValue.hi = N3.frac (318120815481) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318120811915 : Int) * (2199023255552 : Int) = (318120811915 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.lo) = N3.frac (318120811915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (318120815481 : Int) * (2199023255552 : Int) = (318120815481 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.hi) = N3.frac (318120815481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082P08AtanValue.lo = N3.frac (403996328101) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G026082P08AtanValue.hi = N3.frac (807992656203) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318120811915 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880902443637 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880902443637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5763755293266498172231 : Int) * (-1880902443637 : Int) * (11023769708982465851282623037440000 : Int) = (-10841061415630649984015081996044147 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10841061415630649984015081996044147) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2153080021285637861578637312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (403996328101 : Int) * (2153080021285637861578637312 : Int) = (368970236973906393255703125 : Int) * 1002606014388444769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082P08AtanValue.lo) = N3.frac (368970236973906393255703125) (2153080021285637861578637312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2153080021285637861578637312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10841061415630649984015081996044147 : Int) * 2153080021285637861578637312 + (368970236973906393255703125 : Int) * 11023769708982465851282623037440000) * (11023769708982465851282623037440000 : Int) = (-8951933802324249250545881996044147 : Int) * 11023769708982465851282623037440000 * 2153080021285637861578637312 := rfl
  have hBridge57 : ((q11EdgeS001G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P08AtanValue.lo)) = N3.frac (-8951933802324249250545881996044147) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((318120815481 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880902440071 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1880902440071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5763755293266498172231 : Int) * (-1880902440071 : Int) * (11023769708982465851282623037440000 : Int) = (-10841061395077098608226749513868401 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10841061395077098608226749513868401) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (807992656203 : Int) * (4306160042571275723157274624 : Int) = (737940473948726087478046875 : Int) * 1002606014388444769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082P08AtanValue.hi) = N3.frac (737940473948726087478046875) (4306160042571275723157274624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10841061395077098608226749513868401 : Int) * 4306160042571275723157274624 + (737940473948726087478046875 : Int) * 11023769708982465851282623037440000) * (11023769708982465851282623037440000 : Int) = (-8951933781768359824282949513868401 : Int) * 11023769708982465851282623037440000 * 4306160042571275723157274624 := rfl
  have hBridge77 : ((q11EdgeS001G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P08AtanValue.hi)) = N3.frac (-8951933781768359824282949513868401) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11023769708982465851282623037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-892866557138 : Int) * 11023769708982465851282623037440000 ≤ (-8951933802324249250545881996044147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4814172219519182800824812519292928 rfl
  have hInt80 : (-8951933802324249250545881996044147 : Int) * 1099511627776 < ((-892866557138 : Int)+1) * 11023769708982465851282623037440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6209597489463283050457810518147071 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P08AtanValue.lo))) = N3.frac (-892866557138) 1099511627776 := root129_rdn_cert (-892866557138 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11023769708982465851282623037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-892866555087 : Int)-1) * 11023769708982465851282623037440000 < (-8951933781768359824282949513868401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7525712259287805719686176334413823 rfl
  have hInt84 : (-8951933781768359824282949513868401 : Int) * 1099511627776 ≤ (-892866555087 : Int) * 11023769708982465851282623037440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3498057449694660131596446703026176 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P08AtanValue.hi))) = N3.frac (-892866555087) 1099511627776 := root129_rup_cert (-892866555087 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082P08.g.lo = N3.frac (-446433278569) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-892866557138 : Int) * 549755813888 = (-446433278569 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P08AtanValue.lo))) = q11EdgeS001G026082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082P08.g.hi = N3.frac (-892866555087) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-892866555087 : Int) * 1099511627776 = (-892866555087 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P08AtanValue.hi))) = q11EdgeS001G026082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082P08.l.lo = N3.frac (318120811915) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318120811915 : Int) * 2199023255552 = (318120811915 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.lo) = q11EdgeS001G026082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082P08.l.hi = N3.frac (318120815481) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (318120815481 : Int) * 2199023255552 = (318120815481 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P08LogValue.hi) = q11EdgeS001G026082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082P08.a.lo = N3.frac (403996328101) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (403996328101 : Int) * 274877906944 = (403996328101 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G026082P08AtanValue.lo = q11EdgeS001G026082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082P08.a.hi = N3.frac (807992656203) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (807992656203 : Int) * 549755813888 = (807992656203 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G026082P08AtanValue.hi = q11EdgeS001G026082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082P08_exact : edge (q11EdgeS001G026082X - pinnedEdge 8) q11EdgeS001G026082Y = q11EdgeS001G026082P08 := by
  rw [q11EdgeS001G026082P08U_exact]
  exact q11EdgeS001G026082P08AtU_exact

end Li2Lean.P0.Q11Data
end
