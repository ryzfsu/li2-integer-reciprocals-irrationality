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
def q11EdgeS001G026082P04U : Rat := ((8270270329237610094731 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082P04LogArgument : Rat := ((68739026320029048001528295630116074793962361 : Rat) / 25130470502197057979084271764086584025000000)
def q11EdgeS001G026082P04AtanArgument : Rat := ((81883864645916931631 : Rat) / 5787253650000000000)
theorem q11EdgeS001G026082P04U_exact : q11EdgeS001G026082X - pinnedEdge 4 = q11EdgeS001G026082P04U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 32 - (24 : Int) * 5013030071942223845000) * (5013030071942223845000 : Int) = (8270270329237610094731 : Int) * 5013030071942223845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G026082X - pinnedEdge 4) = N3.frac (8270270329237610094731) (5013030071942223845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082P04U = N3.frac (8270270329237610094731) (5013030071942223845000) := rfl
  have hInt9 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8270270329237610094731 : Int) * 5013030071942223845000 = (8270270329237610094731 : Int) * 5013030071942223845000 := rfl
  have hBridge12 : (q11EdgeS001G026082X - pinnedEdge 4) = q11EdgeS001G026082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082P04LogArgument_exact : q11EdgeS001G026082P04U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082P04LogArgument := by
  have hBridge1 : q11EdgeS001G026082P04U = N3.frac (8270270329237610094731) (5013030071942223845000) := rfl
  have hInt2 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8270270329237610094731 : Int) * (8270270329237610094731 : Int) * (25130470502197057979084271764086584025000000 : Int) = (68397371318667967673705795630116074793962361 : Int) * 5013030071942223845000 * 5013030071942223845000 := rfl
  have hBridge6 : (q11EdgeS001G026082P04U * q11EdgeS001G026082P04U) = N3.frac (68397371318667967673705795630116074793962361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04U ^ 2) = (q11EdgeS001G026082P04U * q11EdgeS001G026082P04U) := pow_two q11EdgeS001G026082P04U
  have hBridge8 : (q11EdgeS001G026082P04U ^ 2) = N3.frac (68397371318667967673705795630116074793962361) (25130470502197057979084271764086584025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68397371318667967673705795630116074793962361 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 25130470502197057979084271764086584025000000) * (25130470502197057979084271764086584025000000 : Int) = (68739026320029048001528295630116074793962361 : Int) * 25130470502197057979084271764086584025000000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082P04U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (68739026320029048001528295630116074793962361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082P04LogArgument = N3.frac (68739026320029048001528295630116074793962361) (25130470502197057979084271764086584025000000) := rfl
  have hInt23 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68739026320029048001528295630116074793962361 : Int) * 25130470502197057979084271764086584025000000 = (68739026320029048001528295630116074793962361 : Int) * 25130470502197057979084271764086584025000000 := rfl
  have hBridge26 : ((q11EdgeS001G026082P04U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082P04AtanArgument_exact : q11EdgeS001G026082P04U / q11EdgeS001G026082Y = q11EdgeS001G026082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G026082P04U = N3.frac (8270270329237610094731) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5787253650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8270270329237610094731 : Int) * 1002606014388444769 * (5787253650000000000 : Int) = (81883864645916931631 : Int) * 5013030071942223845000 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082P04U / q11EdgeS001G026082Y) = N3.frac (81883864645916931631) (5787253650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082P04AtanArgument = N3.frac (81883864645916931631) (5787253650000000000) := rfl
  have hInt10 : (5787253650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5787253650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81883864645916931631 : Int) * 5787253650000000000 = (81883864645916931631 : Int) * 5787253650000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082P04U / q11EdgeS001G026082Y) = q11EdgeS001G026082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082P04LogK : Int := 2
def q11EdgeS001G026082P04LogDown : Rat := ((751869714439 : Rat) / 1099511627776)
def q11EdgeS001G026082P04LogUp : Rat := ((93983714305 : Rat) / 137438953472)
def q11EdgeS001G026082P04LogY : Rat := ((-347641913337 : Rat) / 1851381342215)
theorem q11EdgeS001G026082P04LogK_exact : logRed q11EdgeS001G026082P04LogArgument = q11EdgeS001G026082P04LogK := by
  have hBridge1 : q11EdgeS001G026082P04LogArgument = N3.frac (68739026320029048001528295630116074793962361) (25130470502197057979084271764086584025000000) := rfl
  have hInt2 : (25130470502197057979084271764086584025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11034314972478638513299098311919116896888759 : Int) * 68739026320029048001528295630116074793962361 + (30182008221867080093585055722175910008621386 : Int) * 25130470502197057979084271764086584025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082P04LogArgument.num = (68739026320029048001528295630116074793962361 : Int) ∧ q11EdgeS001G026082P04LogArgument.den = (25130470502197057979084271764086584025000000 : Nat) := N3.canonical hInt2 (-11034314972478638513299098311919116896888759) (30182008221867080093585055722175910008621386) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68739026320029048001528295630116074793962361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68739026320029048001528295630116074793962361 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68739026320029048001528295630116074793962361 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25130470502197057979084271764086584025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25130470502197057979084271764086584025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25130470502197057979084271764086584025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50260941004394115958168543528173168050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68739026320029048001528295630116074793962361 : Int) * 1 * (50260941004394115958168543528173168050000000 : Int) = (68739026320029048001528295630116074793962361 : Int) * 25130470502197057979084271764086584025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082P04LogArgument / pow2z (1 : Int)) = N3.frac (68739026320029048001528295630116074793962361) (50260941004394115958168543528173168050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50260941004394115958168543528173168050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50260941004394115958168543528173168049999999 rfl
  have hInt41 : (4 : Int) * 50260941004394115958168543528173168050000000 < (68739026320029048001528295630116074793962361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5173314942510680171910712777655552181887082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G026082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G026082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68739026320029048001528295630116074793962361 : Int) - (Nat.log2 25130470502197057979084271764086584025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G026082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G026082P04LogDown_exact : rdn (q11EdgeS001G026082P04LogArgument / pow2z q11EdgeS001G026082P04LogK) = q11EdgeS001G026082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G026082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P04LogArgument = N3.frac (68739026320029048001528295630116074793962361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100521882008788231916337087056346336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68739026320029048001528295630116074793962361 : Int) * 1 * (100521882008788231916337087056346336100000000 : Int) = (68739026320029048001528295630116074793962361 : Int) * 25130470502197057979084271764086584025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P04LogArgument / pow2z q11EdgeS001G026082P04LogK) = N3.frac (68739026320029048001528295630116074793962361) (100521882008788231916337087056346336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100521882008788231916337087056346336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751869714439 : Int) * 100521882008788231916337087056346336100000000 ≤ (68739026320029048001528295630116074793962361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53986060403944680071670178342402412086139136 rfl
  have hInt18 : (68739026320029048001528295630116074793962361 : Int) * 1099511627776 < ((751869714439 : Int)+1) * 100521882008788231916337087056346336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46535821604843551844666908713943924013860863 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082P04LogArgument / pow2z q11EdgeS001G026082P04LogK)) = N3.frac (751869714439) 1099511627776 := root129_rdn_cert (751869714439 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P04LogDown = N3.frac (751869714439) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751869714439 : Int) * 1099511627776 = (751869714439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082P04LogArgument / pow2z q11EdgeS001G026082P04LogK)) = q11EdgeS001G026082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P04LogUp_exact : rup (q11EdgeS001G026082P04LogArgument / pow2z q11EdgeS001G026082P04LogK) = q11EdgeS001G026082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G026082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P04LogArgument = N3.frac (68739026320029048001528295630116074793962361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100521882008788231916337087056346336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68739026320029048001528295630116074793962361 : Int) * 1 * (100521882008788231916337087056346336100000000 : Int) = (68739026320029048001528295630116074793962361 : Int) * 25130470502197057979084271764086584025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P04LogArgument / pow2z q11EdgeS001G026082P04LogK) = N3.frac (68739026320029048001528295630116074793962361) (100521882008788231916337087056346336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100521882008788231916337087056346336100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751869714440 : Int)-1) * 100521882008788231916337087056346336100000000 < (68739026320029048001528295630116074793962361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53986060403944680071670178342402412086139135 rfl
  have hInt18 : (68739026320029048001528295630116074793962361 : Int) * 1099511627776 ≤ (751869714440 : Int) * 100521882008788231916337087056346336100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46535821604843551844666908713943924013860864 rfl
  have hBridge19 : (rup (q11EdgeS001G026082P04LogArgument / pow2z q11EdgeS001G026082P04LogK)) = N3.frac (751869714440) 1099511627776 := root129_rup_cert (751869714440 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P04LogUp = N3.frac (93983714305) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751869714440 : Int) * 137438953472 = (93983714305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082P04LogArgument / pow2z q11EdgeS001G026082P04LogK)) = q11EdgeS001G026082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P04LogY_exact : logCoordinate q11EdgeS001G026082P04LogDown = q11EdgeS001G026082P04LogY := by
  have hBridge1 : q11EdgeS001G026082P04LogDown = N3.frac (751869714439) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751869714439 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-347641913337 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082P04LogDown - (1 : Rat)) = N3.frac (-347641913337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((751869714439 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1851381342215 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082P04LogDown + (1 : Rat)) = N3.frac (1851381342215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-347641913337 : Int) * 1099511627776 * (1851381342215 : Int) = (-347641913337 : Int) * 1099511627776 * (1851381342215 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082P04LogDown - (1 : Rat)) / (q11EdgeS001G026082P04LogDown + (1 : Rat))) = N3.frac (-347641913337) (1851381342215) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082P04LogDown = ((q11EdgeS001G026082P04LogDown - (1 : Rat)) / (q11EdgeS001G026082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082P04LogDown = N3.frac (-347641913337) (1851381342215) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt23 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-347641913337 : Int) * 1851381342215 = (-347641913337 : Int) * 1851381342215 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082P04LogDown = q11EdgeS001G026082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082P04LogH0 : Rat := ((36866640304515949526447283396725531355282763314596304817010739022779650722870248455618271393102470202365911892957362629787868 : Rat) / 36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125)
def q11EdgeS001G026082P04LogH1 : Rat := ((10858819356153760496480805149887445980111317516935432655619477376813003949132641577935366974325396141 : Rat) / 31884458191444813883387537136837568908925613034546086329266588225076806815234903166507092807902734375)
def q11EdgeS001G026082P04LogH2 : Rat := ((636208174283333834872486036582340940243968576352954185522942912912910155488 : Rat) / 3100744780767139085148382214945358888431887703973993843333015321820455828125)
def q11EdgeS001G026082P04LogH3 : Rat := ((132880157461963945211906742995249113968698011085527 : Rat) / 904636811238125306225006390095231563022458498798125)
def q11EdgeS001G026082P04LogH4 : Rat := ((38791435716497456318448596 : Rat) / 339333674555879679169516275)
def q11EdgeS001G026082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P04LogP1 : Rat := ((120854899908610218475569 : Rat) / 3427612874301814941106225)
def q11EdgeS001G026082P04LogP2 : Rat := ((14605906831920194194038180043283229754249873761 : Rat) / 11748530016079549431493589481756254065226733750625)
def q11EdgeS001G026082P04LogP3 : Rat := ((1765195408246201242965684162671630262459031381905631654453548112645009 : Rat) / 40269412737235572534394574220069595953660879272389530432896302880785140625)
def q11EdgeS001G026082P04LogP4 : Rat := ((213332514382733003890944344092738378014994616043917793399682785587571547329780606484436285121 : Rat) / 138027957538722138023322671588041423848162826989376997096392156818514315217467113274922479687890625)
def q11EdgeS001G026082P04LogP5 : Rat := ((25782279672977347030444186353576883947808535448541627532324948076579293040678739257840380252305957655098846056708849 : Rat) / 473106404273308253673107648483698556688088076470752213321517497966117890032291289745802514826703897248109297803674306640625)
def q11EdgeS001G026082P04LogP6 : Rat := ((3115914829293473071114451023090421347724550686534637231050244203923301108542267300261364070608084489867750859107119521513621772762052610081 : Rat) / 1621625602201830566403127969781685939499491572665828108231843400657293367215587587651368243859709590456913735420848769507777742007401445801025390625)
theorem q11EdgeS001G026082P04LogH6_exact : hsum (q11EdgeS001G026082P04LogY ^ 2) 6 0 = q11EdgeS001G026082P04LogH6 := by
  have hBridge1 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt2 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge6 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge8 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082P04LogH5_exact : hsum (q11EdgeS001G026082P04LogY ^ 2) 5 1 = q11EdgeS001G026082P04LogH5 := by
  have hBridge1 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt2 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge6 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge8 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120854899908610218475569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3427612874301814941106225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH6)) = q11EdgeS001G026082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P04LogY ^ 2) 5 0 q11EdgeS001G026082P04LogH6 q11EdgeS001G026082P04LogH5 q11EdgeS001G026082P04LogH6_exact hBridge32
theorem q11EdgeS001G026082P04LogH4_exact : hsum (q11EdgeS001G026082P04LogY ^ 2) 4 2 = q11EdgeS001G026082P04LogH4 := by
  have hBridge1 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt2 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge6 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge8 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P04LogH4 = N3.frac (38791435716497456318448596) (339333674555879679169516275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37703741617319964352168475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120854899908610218475569 : Int) * (1 : Int) * (37703741617319964352168475 : Int) = (120854899908610218475569 : Int) * 3427612874301814941106225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH5) = N3.frac (120854899908610218475569) (37703741617319964352168475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37703741617319964352168475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339333674555879679169516275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37703741617319964352168475 + (120854899908610218475569 : Int) * 9) * (339333674555879679169516275 : Int) = (38791435716497456318448596 : Int) * 9 * 37703741617319964352168475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH5)) = N3.frac (38791435716497456318448596) (339333674555879679169516275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339333674555879679169516275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339333674555879679169516275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38791435716497456318448596 : Int) * 339333674555879679169516275 = (38791435716497456318448596 : Int) * 339333674555879679169516275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH5)) = q11EdgeS001G026082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P04LogY ^ 2) 4 1 q11EdgeS001G026082P04LogH5 q11EdgeS001G026082P04LogH4 q11EdgeS001G026082P04LogH5_exact hBridge32
theorem q11EdgeS001G026082P04LogH3_exact : hsum (q11EdgeS001G026082P04LogY ^ 2) 3 3 = q11EdgeS001G026082P04LogH3 := by
  have hBridge1 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt2 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge6 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge8 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P04LogH3 = N3.frac (132880157461963945211906742995249113968698011085527) (904636811238125306225006390095231563022458498798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P04LogH4 = N3.frac (38791435716497456318448596) (339333674555879679169516275) := rfl
  have hInt19 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339333674555879679169516275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129233830176875043746429484299318794717494071256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120854899908610218475569 : Int) * (38791435716497456318448596 : Int) * (129233830176875043746429484299318794717494071256875 : Int) = (520903897869843066496751242275759893029134261236 : Int) * 3427612874301814941106225 * 339333674555879679169516275 := rfl
  have hBridge23 : ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH4) = N3.frac (520903897869843066496751242275759893029134261236) (129233830176875043746429484299318794717494071256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129233830176875043746429484299318794717494071256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (904636811238125306225006390095231563022458498798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129233830176875043746429484299318794717494071256875 + (520903897869843066496751242275759893029134261236 : Int) * 7) * (904636811238125306225006390095231563022458498798125 : Int) = (132880157461963945211906742995249113968698011085527 : Int) * 7 * 129233830176875043746429484299318794717494071256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH4)) = N3.frac (132880157461963945211906742995249113968698011085527) (904636811238125306225006390095231563022458498798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (904636811238125306225006390095231563022458498798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (904636811238125306225006390095231563022458498798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132880157461963945211906742995249113968698011085527 : Int) * 904636811238125306225006390095231563022458498798125 = (132880157461963945211906742995249113968698011085527 : Int) * 904636811238125306225006390095231563022458498798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH4)) = q11EdgeS001G026082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P04LogY ^ 2) 3 2 q11EdgeS001G026082P04LogH4 q11EdgeS001G026082P04LogH3 q11EdgeS001G026082P04LogH4_exact hBridge32
theorem q11EdgeS001G026082P04LogH2_exact : hsum (q11EdgeS001G026082P04LogY ^ 2) 2 4 = q11EdgeS001G026082P04LogH2 := by
  have hBridge1 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt2 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge6 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge8 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P04LogH2 = N3.frac (636208174283333834872486036582340940243968576352954185522942912912910155488) (3100744780767139085148382214945358888431887703973993843333015321820455828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P04LogH3 = N3.frac (132880157461963945211906742995249113968698011085527) (904636811238125306225006390095231563022458498798125) := rfl
  have hInt19 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (904636811238125306225006390095231563022458498798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3100744780767139085148382214945358888431887703973993843333015321820455828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120854899908610218475569 : Int) * (132880157461963945211906742995249113968698011085527 : Int) * (3100744780767139085148382214945358888431887703973993843333015321820455828125 : Int) = (16059218129906017842809593593269162557591035558155416856339848548818989863 : Int) * 3427612874301814941106225 * 904636811238125306225006390095231563022458498798125 := rfl
  have hBridge23 : ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH3) = N3.frac (16059218129906017842809593593269162557591035558155416856339848548818989863) (3100744780767139085148382214945358888431887703973993843333015321820455828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3100744780767139085148382214945358888431887703973993843333015321820455828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3100744780767139085148382214945358888431887703973993843333015321820455828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3100744780767139085148382214945358888431887703973993843333015321820455828125 + (16059218129906017842809593593269162557591035558155416856339848548818989863 : Int) * 5) * (3100744780767139085148382214945358888431887703973993843333015321820455828125 : Int) = (636208174283333834872486036582340940243968576352954185522942912912910155488 : Int) * 5 * 3100744780767139085148382214945358888431887703973993843333015321820455828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH3)) = N3.frac (636208174283333834872486036582340940243968576352954185522942912912910155488) (3100744780767139085148382214945358888431887703973993843333015321820455828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3100744780767139085148382214945358888431887703973993843333015321820455828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3100744780767139085148382214945358888431887703973993843333015321820455828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (636208174283333834872486036582340940243968576352954185522942912912910155488 : Int) * 3100744780767139085148382214945358888431887703973993843333015321820455828125 = (636208174283333834872486036582340940243968576352954185522942912912910155488 : Int) * 3100744780767139085148382214945358888431887703973993843333015321820455828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH3)) = q11EdgeS001G026082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P04LogY ^ 2) 2 3 q11EdgeS001G026082P04LogH3 q11EdgeS001G026082P04LogH2 q11EdgeS001G026082P04LogH3_exact hBridge32
theorem q11EdgeS001G026082P04LogH1_exact : hsum (q11EdgeS001G026082P04LogY ^ 2) 1 5 = q11EdgeS001G026082P04LogH1 := by
  have hBridge1 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt2 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge6 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge8 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P04LogH1 = N3.frac (10858819356153760496480805149887445980111317516935432655619477376813003949132641577935366974325396141) (31884458191444813883387537136837568908925613034546086329266588225076806815234903166507092807902734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P04LogH2 = N3.frac (636208174283333834872486036582340940243968576352954185522942912912910155488) (3100744780767139085148382214945358888431887703973993843333015321820455828125) := rfl
  have hInt19 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3100744780767139085148382214945358888431887703973993843333015321820455828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10628152730481604627795845712279189636308537678182028776422196075025602271744967722169030935967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120854899908610218475569 : Int) * (636208174283333834872486036582340940243968576352954185522942912912910155488 : Int) * (10628152730481604627795845712279189636308537678182028776422196075025602271744967722169030935967578125 : Int) = (76888875224051956228319812536085447934259946251134626399093767262467225795891285255445346119272672 : Int) * 3427612874301814941106225 * 3100744780767139085148382214945358888431887703973993843333015321820455828125 := rfl
  have hBridge23 : ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH2) = N3.frac (76888875224051956228319812536085447934259946251134626399093767262467225795891285255445346119272672) (10628152730481604627795845712279189636308537678182028776422196075025602271744967722169030935967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10628152730481604627795845712279189636308537678182028776422196075025602271744967722169030935967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31884458191444813883387537136837568908925613034546086329266588225076806815234903166507092807902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10628152730481604627795845712279189636308537678182028776422196075025602271744967722169030935967578125 + (76888875224051956228319812536085447934259946251134626399093767262467225795891285255445346119272672 : Int) * 3) * (31884458191444813883387537136837568908925613034546086329266588225076806815234903166507092807902734375 : Int) = (10858819356153760496480805149887445980111317516935432655619477376813003949132641577935366974325396141 : Int) * 3 * 10628152730481604627795845712279189636308537678182028776422196075025602271744967722169030935967578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH2)) = N3.frac (10858819356153760496480805149887445980111317516935432655619477376813003949132641577935366974325396141) (31884458191444813883387537136837568908925613034546086329266588225076806815234903166507092807902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31884458191444813883387537136837568908925613034546086329266588225076806815234903166507092807902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31884458191444813883387537136837568908925613034546086329266588225076806815234903166507092807902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10858819356153760496480805149887445980111317516935432655619477376813003949132641577935366974325396141 : Int) * 31884458191444813883387537136837568908925613034546086329266588225076806815234903166507092807902734375 = (10858819356153760496480805149887445980111317516935432655619477376813003949132641577935366974325396141 : Int) * 31884458191444813883387537136837568908925613034546086329266588225076806815234903166507092807902734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH2)) = q11EdgeS001G026082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P04LogY ^ 2) 1 4 q11EdgeS001G026082P04LogH2 q11EdgeS001G026082P04LogH1 q11EdgeS001G026082P04LogH2_exact hBridge32
theorem q11EdgeS001G026082P04LogH0_exact : hsum (q11EdgeS001G026082P04LogY ^ 2) 0 6 = q11EdgeS001G026082P04LogH0 := by
  have hBridge1 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt2 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge6 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge8 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P04LogH0 = N3.frac (36866640304515949526447283396725531355282763314596304817010739022779650722870248455618271393102470202365911892957362629787868) (36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P04LogH1 = N3.frac (10858819356153760496480805149887445980111317516935432655619477376813003949132641577935366974325396141) (31884458191444813883387537136837568908925613034546086329266588225076806815234903166507092807902734375) := rfl
  have hInt19 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31884458191444813883387537136837568908925613034546086329266588225076806815234903166507092807902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120854899908610218475569 : Int) * (10858819356153760496480805149887445980111317516935432655619477376813003949132641577935366974325396141 : Int) * (36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 : Int) = (437447175471213993617994463480742490299981426348384391253891679388573190383819145191477751446270114261495962074441018459743 : Int) * 3427612874301814941106225 * 31884458191444813883387537136837568908925613034546086329266588225076806815234903166507092807902734375 := rfl
  have hBridge23 : ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH1) = N3.frac (437447175471213993617994463480742490299981426348384391253891679388573190383819145191477751446270114261495962074441018459743) (36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 + (437447175471213993617994463480742490299981426348384391253891679388573190383819145191477751446270114261495962074441018459743 : Int) * 1) * (36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 : Int) = (36866640304515949526447283396725531355282763314596304817010739022779650722870248455618271393102470202365911892957362629787868 : Int) * 1 * 36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH1)) = N3.frac (36866640304515949526447283396725531355282763314596304817010739022779650722870248455618271393102470202365911892957362629787868) (36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36866640304515949526447283396725531355282763314596304817010739022779650722870248455618271393102470202365911892957362629787868 : Int) * 36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 = (36866640304515949526447283396725531355282763314596304817010739022779650722870248455618271393102470202365911892957362629787868 : Int) * 36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P04LogY ^ 2) * q11EdgeS001G026082P04LogH1)) = q11EdgeS001G026082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P04LogY ^ 2) 0 5 q11EdgeS001G026082P04LogH1 q11EdgeS001G026082P04LogH0 q11EdgeS001G026082P04LogH1_exact hBridge32
theorem q11EdgeS001G026082P04LogP0_exact : (q11EdgeS001G026082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P04LogP0 := by
  have hBridge1 : q11EdgeS001G026082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082P04LogP1_exact : (q11EdgeS001G026082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P04LogP1 := by
  have hBridge1 : q11EdgeS001G026082P04LogP1 = N3.frac (120854899908610218475569) (3427612874301814941106225) := rfl
  have hBridge2 : q11EdgeS001G026082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt4 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge8 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge10 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120854899908610218475569 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1 * 3427612874301814941106225 := rfl
  have hBridge15 : (q11EdgeS001G026082P04LogP0 * (q11EdgeS001G026082P04LogY ^ 2)) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120854899908610218475569 : Int) * 3427612874301814941106225 = (120854899908610218475569 : Int) * 3427612874301814941106225 := rfl
  have hBridge19 : (q11EdgeS001G026082P04LogP0 * (q11EdgeS001G026082P04LogY ^ 2)) = q11EdgeS001G026082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P04LogY ^ 2) 0 q11EdgeS001G026082P04LogP0 q11EdgeS001G026082P04LogP1 q11EdgeS001G026082P04LogP0_exact hBridge19
theorem q11EdgeS001G026082P04LogP2_exact : (q11EdgeS001G026082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P04LogP2 := by
  have hBridge1 : q11EdgeS001G026082P04LogP2 = N3.frac (14605906831920194194038180043283229754249873761) (11748530016079549431493589481756254065226733750625) := rfl
  have hBridge2 : q11EdgeS001G026082P04LogP1 = N3.frac (120854899908610218475569) (3427612874301814941106225) := rfl
  have hBridge3 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt4 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge8 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge10 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge9.trans hBridge8
  have hInt11 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11748530016079549431493589481756254065226733750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120854899908610218475569 : Int) * (120854899908610218475569 : Int) * (11748530016079549431493589481756254065226733750625 : Int) = (14605906831920194194038180043283229754249873761 : Int) * 3427612874301814941106225 * 3427612874301814941106225 := rfl
  have hBridge15 : (q11EdgeS001G026082P04LogP1 * (q11EdgeS001G026082P04LogY ^ 2)) = N3.frac (14605906831920194194038180043283229754249873761) (11748530016079549431493589481756254065226733750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11748530016079549431493589481756254065226733750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11748530016079549431493589481756254065226733750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14605906831920194194038180043283229754249873761 : Int) * 11748530016079549431493589481756254065226733750625 = (14605906831920194194038180043283229754249873761 : Int) * 11748530016079549431493589481756254065226733750625 := rfl
  have hBridge19 : (q11EdgeS001G026082P04LogP1 * (q11EdgeS001G026082P04LogY ^ 2)) = q11EdgeS001G026082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P04LogY ^ 2) 1 q11EdgeS001G026082P04LogP1 q11EdgeS001G026082P04LogP2 q11EdgeS001G026082P04LogP1_exact hBridge19
theorem q11EdgeS001G026082P04LogP3_exact : (q11EdgeS001G026082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P04LogP3 := by
  have hBridge1 : q11EdgeS001G026082P04LogP3 = N3.frac (1765195408246201242965684162671630262459031381905631654453548112645009) (40269412737235572534394574220069595953660879272389530432896302880785140625) := rfl
  have hBridge2 : q11EdgeS001G026082P04LogP2 = N3.frac (14605906831920194194038180043283229754249873761) (11748530016079549431493589481756254065226733750625) := rfl
  have hBridge3 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt4 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge8 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge10 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge9.trans hBridge8
  have hInt11 : (11748530016079549431493589481756254065226733750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40269412737235572534394574220069595953660879272389530432896302880785140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14605906831920194194038180043283229754249873761 : Int) * (120854899908610218475569 : Int) * (40269412737235572534394574220069595953660879272389530432896302880785140625 : Int) = (1765195408246201242965684162671630262459031381905631654453548112645009 : Int) * 11748530016079549431493589481756254065226733750625 * 3427612874301814941106225 := rfl
  have hBridge15 : (q11EdgeS001G026082P04LogP2 * (q11EdgeS001G026082P04LogY ^ 2)) = N3.frac (1765195408246201242965684162671630262459031381905631654453548112645009) (40269412737235572534394574220069595953660879272389530432896302880785140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40269412737235572534394574220069595953660879272389530432896302880785140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40269412737235572534394574220069595953660879272389530432896302880785140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1765195408246201242965684162671630262459031381905631654453548112645009 : Int) * 40269412737235572534394574220069595953660879272389530432896302880785140625 = (1765195408246201242965684162671630262459031381905631654453548112645009 : Int) * 40269412737235572534394574220069595953660879272389530432896302880785140625 := rfl
  have hBridge19 : (q11EdgeS001G026082P04LogP2 * (q11EdgeS001G026082P04LogY ^ 2)) = q11EdgeS001G026082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P04LogY ^ 2) 2 q11EdgeS001G026082P04LogP2 q11EdgeS001G026082P04LogP3 q11EdgeS001G026082P04LogP2_exact hBridge19
theorem q11EdgeS001G026082P04LogP4_exact : (q11EdgeS001G026082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P04LogP4 := by
  have hBridge1 : q11EdgeS001G026082P04LogP4 = N3.frac (213332514382733003890944344092738378014994616043917793399682785587571547329780606484436285121) (138027957538722138023322671588041423848162826989376997096392156818514315217467113274922479687890625) := rfl
  have hBridge2 : q11EdgeS001G026082P04LogP3 = N3.frac (1765195408246201242965684162671630262459031381905631654453548112645009) (40269412737235572534394574220069595953660879272389530432896302880785140625) := rfl
  have hBridge3 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt4 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge8 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge10 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge9.trans hBridge8
  have hInt11 : (40269412737235572534394574220069595953660879272389530432896302880785140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138027957538722138023322671588041423848162826989376997096392156818514315217467113274922479687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1765195408246201242965684162671630262459031381905631654453548112645009 : Int) * (120854899908610218475569 : Int) * (138027957538722138023322671588041423848162826989376997096392156818514315217467113274922479687890625 : Int) = (213332514382733003890944344092738378014994616043917793399682785587571547329780606484436285121 : Int) * 40269412737235572534394574220069595953660879272389530432896302880785140625 * 3427612874301814941106225 := rfl
  have hBridge15 : (q11EdgeS001G026082P04LogP3 * (q11EdgeS001G026082P04LogY ^ 2)) = N3.frac (213332514382733003890944344092738378014994616043917793399682785587571547329780606484436285121) (138027957538722138023322671588041423848162826989376997096392156818514315217467113274922479687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138027957538722138023322671588041423848162826989376997096392156818514315217467113274922479687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138027957538722138023322671588041423848162826989376997096392156818514315217467113274922479687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (213332514382733003890944344092738378014994616043917793399682785587571547329780606484436285121 : Int) * 138027957538722138023322671588041423848162826989376997096392156818514315217467113274922479687890625 = (213332514382733003890944344092738378014994616043917793399682785587571547329780606484436285121 : Int) * 138027957538722138023322671588041423848162826989376997096392156818514315217467113274922479687890625 := rfl
  have hBridge19 : (q11EdgeS001G026082P04LogP3 * (q11EdgeS001G026082P04LogY ^ 2)) = q11EdgeS001G026082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P04LogY ^ 2) 3 q11EdgeS001G026082P04LogP3 q11EdgeS001G026082P04LogP4 q11EdgeS001G026082P04LogP3_exact hBridge19
theorem q11EdgeS001G026082P04LogP5_exact : (q11EdgeS001G026082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P04LogP5 := by
  have hBridge1 : q11EdgeS001G026082P04LogP5 = N3.frac (25782279672977347030444186353576883947808535448541627532324948076579293040678739257840380252305957655098846056708849) (473106404273308253673107648483698556688088076470752213321517497966117890032291289745802514826703897248109297803674306640625) := rfl
  have hBridge2 : q11EdgeS001G026082P04LogP4 = N3.frac (213332514382733003890944344092738378014994616043917793399682785587571547329780606484436285121) (138027957538722138023322671588041423848162826989376997096392156818514315217467113274922479687890625) := rfl
  have hBridge3 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt4 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge8 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge10 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge9.trans hBridge8
  have hInt11 : (138027957538722138023322671588041423848162826989376997096392156818514315217467113274922479687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (473106404273308253673107648483698556688088076470752213321517497966117890032291289745802514826703897248109297803674306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213332514382733003890944344092738378014994616043917793399682785587571547329780606484436285121 : Int) * (120854899908610218475569 : Int) * (473106404273308253673107648483698556688088076470752213321517497966117890032291289745802514826703897248109297803674306640625 : Int) = (25782279672977347030444186353576883947808535448541627532324948076579293040678739257840380252305957655098846056708849 : Int) * 138027957538722138023322671588041423848162826989376997096392156818514315217467113274922479687890625 * 3427612874301814941106225 := rfl
  have hBridge15 : (q11EdgeS001G026082P04LogP4 * (q11EdgeS001G026082P04LogY ^ 2)) = N3.frac (25782279672977347030444186353576883947808535448541627532324948076579293040678739257840380252305957655098846056708849) (473106404273308253673107648483698556688088076470752213321517497966117890032291289745802514826703897248109297803674306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (473106404273308253673107648483698556688088076470752213321517497966117890032291289745802514826703897248109297803674306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473106404273308253673107648483698556688088076470752213321517497966117890032291289745802514826703897248109297803674306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25782279672977347030444186353576883947808535448541627532324948076579293040678739257840380252305957655098846056708849 : Int) * 473106404273308253673107648483698556688088076470752213321517497966117890032291289745802514826703897248109297803674306640625 = (25782279672977347030444186353576883947808535448541627532324948076579293040678739257840380252305957655098846056708849 : Int) * 473106404273308253673107648483698556688088076470752213321517497966117890032291289745802514826703897248109297803674306640625 := rfl
  have hBridge19 : (q11EdgeS001G026082P04LogP4 * (q11EdgeS001G026082P04LogY ^ 2)) = q11EdgeS001G026082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P04LogY ^ 2) 4 q11EdgeS001G026082P04LogP4 q11EdgeS001G026082P04LogP5 q11EdgeS001G026082P04LogP4_exact hBridge19
theorem q11EdgeS001G026082P04LogP6_exact : (q11EdgeS001G026082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P04LogP6 := by
  have hBridge1 : q11EdgeS001G026082P04LogP6 = N3.frac (3115914829293473071114451023090421347724550686534637231050244203923301108542267300261364070608084489867750859107119521513621772762052610081) (1621625602201830566403127969781685939499491572665828108231843400657293367215587587651368243859709590456913735420848769507777742007401445801025390625) := rfl
  have hBridge2 : q11EdgeS001G026082P04LogP5 = N3.frac (25782279672977347030444186353576883947808535448541627532324948076579293040678739257840380252305957655098846056708849) (473106404273308253673107648483698556688088076470752213321517497966117890032291289745802514826703897248109297803674306640625) := rfl
  have hBridge3 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hInt4 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge8 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge10 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge9.trans hBridge8
  have hInt11 : (473106404273308253673107648483698556688088076470752213321517497966117890032291289745802514826703897248109297803674306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1621625602201830566403127969781685939499491572665828108231843400657293367215587587651368243859709590456913735420848769507777742007401445801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25782279672977347030444186353576883947808535448541627532324948076579293040678739257840380252305957655098846056708849 : Int) * (120854899908610218475569 : Int) * (1621625602201830566403127969781685939499491572665828108231843400657293367215587587651368243859709590456913735420848769507777742007401445801025390625 : Int) = (3115914829293473071114451023090421347724550686534637231050244203923301108542267300261364070608084489867750859107119521513621772762052610081 : Int) * 473106404273308253673107648483698556688088076470752213321517497966117890032291289745802514826703897248109297803674306640625 * 3427612874301814941106225 := rfl
  have hBridge15 : (q11EdgeS001G026082P04LogP5 * (q11EdgeS001G026082P04LogY ^ 2)) = N3.frac (3115914829293473071114451023090421347724550686534637231050244203923301108542267300261364070608084489867750859107119521513621772762052610081) (1621625602201830566403127969781685939499491572665828108231843400657293367215587587651368243859709590456913735420848769507777742007401445801025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1621625602201830566403127969781685939499491572665828108231843400657293367215587587651368243859709590456913735420848769507777742007401445801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1621625602201830566403127969781685939499491572665828108231843400657293367215587587651368243859709590456913735420848769507777742007401445801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3115914829293473071114451023090421347724550686534637231050244203923301108542267300261364070608084489867750859107119521513621772762052610081 : Int) * 1621625602201830566403127969781685939499491572665828108231843400657293367215587587651368243859709590456913735420848769507777742007401445801025390625 = (3115914829293473071114451023090421347724550686534637231050244203923301108542267300261364070608084489867750859107119521513621772762052610081 : Int) * 1621625602201830566403127969781685939499491572665828108231843400657293367215587587651368243859709590456913735420848769507777742007401445801025390625 := rfl
  have hBridge19 : (q11EdgeS001G026082P04LogP5 * (q11EdgeS001G026082P04LogY ^ 2)) = q11EdgeS001G026082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P04LogY ^ 2) 5 q11EdgeS001G026082P04LogP5 q11EdgeS001G026082P04LogP6 q11EdgeS001G026082P04LogP5_exact hBridge19
def q11EdgeS001G026082P04LogPositive : QI := ⟨((1106368217297 : Rat) / 1099511627776), ((17287003421 : Rat) / 17179869184)⟩
theorem q11EdgeS001G026082P04LogPositive_exact : logPos q11EdgeS001G026082P04LogArgument q11EdgeS001G026082P04LogK = q11EdgeS001G026082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082P04LogArgument q11EdgeS001G026082P04LogK q11EdgeS001G026082P04LogDown q11EdgeS001G026082P04LogUp q11EdgeS001G026082P04LogY q11EdgeS001G026082P04LogH0 q11EdgeS001G026082P04LogP6 q11EdgeS001G026082P04LogPositive
    q11EdgeS001G026082P04LogDown_exact q11EdgeS001G026082P04LogUp_exact q11EdgeS001G026082P04LogY_exact q11EdgeS001G026082P04LogH0_exact q11EdgeS001G026082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P04LogDown = N3.frac (751869714439) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082P04LogUp = N3.frac (93983714305) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G026082P04LogY = N3.frac (-347641913337) (1851381342215) := rfl
  have hBridge7 : q11EdgeS001G026082P04LogH0 = N3.frac (36866640304515949526447283396725531355282763314596304817010739022779650722870248455618271393102470202365911892957362629787868) (36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125) := rfl
  have hBridge8 : q11EdgeS001G026082P04LogP6 = N3.frac (3115914829293473071114451023090421347724550686534637231050244203923301108542267300261364070608084489867750859107119521513621772762052610081) (1621625602201830566403127969781685939499491572665828108231843400657293367215587587651368243859709590456913735420848769507777742007401445801025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (751869714439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751869714438 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1851381342215 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851381342214 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-347641913337 : Int) * 1 < (0 : Int) * 1851381342215 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347641913336 rfl
  have hBridge16 : q11EdgeS001G026082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G026082P04LogY) = N3.frac (347641913337) (1851381342215) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-347641913337) (1851381342215))
  have hInt18 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-347641913337 : Int) * (36866640304515949526447283396725531355282763314596304817010739022779650722870248455618271393102470202365911892957362629787868 : Int) * (67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875 : Int) = (-12816389373768885015007452684103536160988486561342771466335682978755487405447188317503705194394675205651515194654461079980796421949995516 : Int) * 1851381342215 * 36429193129044735532829288933244788864982781888247920425756847343391077532486429310426793641656200088104415930882921611328125 := rfl
  have hBridge22 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogH0) = N3.frac (-12816389373768885015007452684103536160988486561342771466335682978755487405447188317503705194394675205651515194654461079980796421949995516) (67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12816389373768885015007452684103536160988486561342771466335682978755487405447188317503705194394675205651515194654461079980796421949995516 : Int) * (67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875 : Int) = (-25632778747537770030014905368207072321976973122685542932671365957510974810894376635007410388789350411303030389308922159961592843899991032 : Int) * 1 * 67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogH0)) = N3.frac (-25632778747537770030014905368207072321976973122685542932671365957510974810894376635007410388789350411303030389308922159961592843899991032) (67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1621625602201830566403127969781685939499491572665828108231843400657293367215587587651368243859709590456913735420848769507777742007401445801025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3002247383974632733357436745468825675196161993112142048682744525512589807424611425295884098798216573740228906609920382785840720879564877191433963518607177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347641913337 : Int) * (3115914829293473071114451023090421347724550686534637231050244203923301108542267300261364070608084489867750859107119521513621772762052610081 : Int) * (3002247383974632733357436745468825675196161993112142048682744525512589807424611425295884098798216573740228906609920382785840720879564877191433963518607177734375 : Int) = (1083222593050714714328113220577531244080472991915538209125502641032990799370806919198950085683741257118178498752824541897739407391541800596013654550297 : Int) * 1851381342215 * 1621625602201830566403127969781685939499491572665828108231843400657293367215587587651368243859709590456913735420848769507777742007401445801025390625 := rfl
  have hBridge32 : ((-q11EdgeS001G026082P04LogY) * q11EdgeS001G026082P04LogP6) = N3.frac (1083222593050714714328113220577531244080472991915538209125502641032990799370806919198950085683741257118178498752824541897739407391541800596013654550297) (3002247383974632733357436745468825675196161993112142048682744525512589807424611425295884098798216573740228906609920382785840720879564877191433963518607177734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1851381342215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-347641913337 : Int) * (-347641913337 : Int) * (3427612874301814941106225 : Int) = (120854899908610218475569 : Int) * 1851381342215 * 1851381342215 := rfl
  have hBridge37 : (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) = N3.frac (120854899908610218475569) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G026082P04LogY ^ 2) = (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogY) := pow_two q11EdgeS001G026082P04LogY
  have hBridge39 : (q11EdgeS001G026082P04LogY ^ 2) = N3.frac (120854899908610218475569) (3427612874301814941106225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3427612874301814941106225 - (120854899908610218475569 : Int) * 1) * (3427612874301814941106225 : Int) = (3306757974393204722630656 : Int) * 1 * 3427612874301814941106225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G026082P04LogY ^ 2)) = N3.frac (3306757974393204722630656) (3427612874301814941106225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3002247383974632733357436745468825675196161993112142048682744525512589807424611425295884098798216573740228906609920382785840720879564877191433963518607177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3427612874301814941106225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2896390532458094775104701701971863279506701442823243086801285825872136081007881445182170577877156245127824029376260926958919188594934267108036863590400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3306757974393204722630656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1083222593050714714328113220577531244080472991915538209125502641032990799370806919198950085683741257118178498752824541897739407391541800596013654550297 : Int) * 3427612874301814941106225 * (2896390532458094775104701701971863279506701442823243086801285825872136081007881445182170577877156245127824029376260926958919188594934267108036863590400000000000 : Int) = (1083222593050714714328113220577531244080472991915538209125502641032990799370806919198950085683741257118178498752824541897739407391541800596013654550297 : Int) * 3002247383974632733357436745468825675196161993112142048682744525512589807424611425295884098798216573740228906609920382785840720879564877191433963518607177734375 * (3306757974393204722630656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G026082P04LogY) * q11EdgeS001G026082P04LogP6) / ((1 : Rat) - (q11EdgeS001G026082P04LogY ^ 2))) = N3.frac (1083222593050714714328113220577531244080472991915538209125502641032990799370806919198950085683741257118178498752824541897739407391541800596013654550297) (2896390532458094775104701701971863279506701442823243086801285825872136081007881445182170577877156245127824029376260926958919188594934267108036863590400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2896390532458094775104701701971863279506701442823243086801285825872136081007881445182170577877156245127824029376260926958919188594934267108036863590400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1448195266229047387552350850985931639753350721411621543400642912936068040503940722591085288938578122563912014688130463479459594297467133554018431795200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1083222593050714714328113220577531244080472991915538209125502641032990799370806919198950085683741257118178498752824541897739407391541800596013654550297 : Int) * (1448195266229047387552350850985931639753350721411621543400642912936068040503940722591085288938578122563912014688130463479459594297467133554018431795200000000000 : Int) = (1083222593050714714328113220577531244080472991915538209125502641032990799370806919198950085683741257118178498752824541897739407391541800596013654550297 : Int) * 1 * 2896390532458094775104701701971863279506701442823243086801285825872136081007881445182170577877156245127824029376260926958919188594934267108036863590400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G026082P04LogY) * q11EdgeS001G026082P04LogP6) / ((1 : Rat) - (q11EdgeS001G026082P04LogY ^ 2)))) = N3.frac (1083222593050714714328113220577531244080472991915538209125502641032990799370806919198950085683741257118178498752824541897739407391541800596013654550297) (1448195266229047387552350850985931639753350721411621543400642912936068040503940722591085288938578122563912014688130463479459594297467133554018431795200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G026082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G026082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G026082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G026082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((93983714305 : Int) * 1099511627776 - (751869714439 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G026082P04LogUp - q11EdgeS001G026082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751869714439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (751869714439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (751869714439 : Int) = (1 : Int) * 1099511627776 * (751869714439 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G026082P04LogUp - q11EdgeS001G026082P04LogDown) / q11EdgeS001G026082P04LogDown) = N3.frac (1) (751869714439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1448195266229047387552350850985931639753350721411621543400642912936068040503940722591085288938578122563912014688130463479459594297467133554018431795200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22302207099927329768306203105183347252201601109738971768369900859215447823760687127902713449654103087484245026197209137583677752180993856731883849646080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25632778747537770030014905368207072321976973122685542932671365957510974810894376635007410388789350411303030389308922159961592843899991032 : Int) * 1448195266229047387552350850985931639753350721411621543400642912936068040503940722591085288938578122563912014688130463479459594297467133554018431795200000000000 - (1083222593050714714328113220577531244080472991915538209125502641032990799370806919198950085683741257118178498752824541897739407391541800596013654550297 : Int) * 67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875) * (22302207099927329768306203105183347252201601109738971768369900859215447823760687127902713449654103087484245026197209137583677752180993856731883849646080000000000 : Int) = (-8476139569609346290041863643466270087004311257690578975151901947071945079994886474444107467532872613514369091760042180470977056578684660046755012588874864902273 : Int) * 67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875 * 1448195266229047387552350850985931639753350721411621543400642912936068040503940722591085288938578122563912014688130463479459594297467133554018431795200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P04LogY) * q11EdgeS001G026082P04LogP6) / ((1 : Rat) - (q11EdgeS001G026082P04LogY ^ 2))))) = N3.frac (-8476139569609346290041863643466270087004311257690578975151901947071945079994886474444107467532872613514369091760042180470977056578684660046755012588874864902273) (22302207099927329768306203105183347252201601109738971768369900859215447823760687127902713449654103087484245026197209137583677752180993856731883849646080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G026082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22302207099927329768306203105183347252201601109738971768369900859215447823760687127902713449654103087484245026197209137583677752180993856731883849646080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1088974956051139148843076323495280627548906304186473230877436565391379288269564801167124680158891752318566651669785602421078015243212590660736516096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8476139569609346290041863643466270087004311257690578975151901947071945079994886474444107467532872613514369091760042180470977056578684660046755012588874864902273 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 22302207099927329768306203105183347252201601109738971768369900859215447823760687127902713449654103087484245026197209137583677752180993856731883849646080000000000) * (1088974956051139148843076323495280627548906304186473230877436565391379288269564801167124680158891752318566651669785602421078015243212590660736516096000000000000000000000 : Int) = (1095765838552143549224745033443433330571725443896965976330552551059775773613517785926553578769862418027565175136970815298584888776348102933736079284140409004164342923939 : Int) * 22302207099927329768306203105183347252201601109738971768369900859215447823760687127902713449654103087484245026197209137583677752180993856731883849646080000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P04LogY) * q11EdgeS001G026082P04LogP6) / ((1 : Rat) - (q11EdgeS001G026082P04LogY ^ 2))))) + ((q11EdgeS001G026082P04LogK : Rat) * L2.lo)) = N3.frac (1095765838552143549224745033443433330571725443896965976330552551059775773613517785926553578769862418027565175136970815298584888776348102933736079284140409004164342923939) (1088974956051139148843076323495280627548906304186473230877436565391379288269564801167124680158891752318566651669785602421078015243212590660736516096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1448195266229047387552350850985931639753350721411621543400642912936068040503940722591085288938578122563912014688130463479459594297467133554018431795200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (111511035499636648841531015525916736261008005548694858841849504296077239118803435639513567248270515437421225130986045687918388760904969283659419248230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25632778747537770030014905368207072321976973122685542932671365957510974810894376635007410388789350411303030389308922159961592843899991032 : Int) * 1448195266229047387552350850985931639753350721411621543400642912936068040503940722591085288938578122563912014688130463479459594297467133554018431795200000000000 + (1083222593050714714328113220577531244080472991915538209125502641032990799370806919198950085683741257118178498752824541897739407391541800596013654550297 : Int) * 67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875) * (111511035499636648841531015525916736261008005548694858841849504296077239118803435639513567248270515437421225130986045687918388760904969283659419248230400000000000 : Int) = (-42380697681230452120399252210801914466081744700060054120766625530032318680893849269116271781026049872275691862600722094419905830641554561936337771158271523765627 : Int) * 67444328471060298171549192141694782744006109145129027052520226291834230131749855763010674106788283454691354821186652082801294611279296875 * 1448195266229047387552350850985931639753350721411621543400642912936068040503940722591085288938578122563912014688130463479459594297467133554018431795200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P04LogY) * q11EdgeS001G026082P04LogP6) / ((1 : Rat) - (q11EdgeS001G026082P04LogY ^ 2))))) = N3.frac (-42380697681230452120399252210801914466081744700060054120766625530032318680893849269116271781026049872275691862600722094419905830641554561936337771158271523765627) (111511035499636648841531015525916736261008005548694858841849504296077239118803435639513567248270515437421225130986045687918388760904969283659419248230400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (111511035499636648841531015525916736261008005548694858841849504296077239118803435639513567248270515437421225130986045687918388760904969283659419248230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751869714439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (111511035499636648841531015525916736261008005548694858841849504296077239118803435639513567248270515437421225130986045687918388760904969283659419248230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42380697681230452120399252210801914466081744700060054120766625530032318680893849269116271781026049872275691862600722094419905830641554561936337771158271523765627 : Int) * 751869714439 + (1 : Int) * 111511035499636648841531015525916736261008005548694858841849504296077239118803435639513567248270515437421225130986045687918388760904969283659419248230400000000000) * (111511035499636648841531015525916736261008005548694858841849504296077239118803435639513567248270515437421225130986045687918388760904969283659419248230400000000000 : Int) = (-42380697681082140473636302751299418528594999463631596454819727257320191373987252215538439639327567710720456181815376933853670388154585297592322097404671523765627 : Int) * 111511035499636648841531015525916736261008005548694858841849504296077239118803435639513567248270515437421225130986045687918388760904969283659419248230400000000000 * 751869714439 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P04LogY) * q11EdgeS001G026082P04LogP6) / ((1 : Rat) - (q11EdgeS001G026082P04LogY ^ 2))))) + ((q11EdgeS001G026082P04LogUp - q11EdgeS001G026082P04LogDown) / q11EdgeS001G026082P04LogDown)) = N3.frac (-42380697681082140473636302751299418528594999463631596454819727257320191373987252215538439639327567710720456181815376933853670388154585297592322097404671523765627) (111511035499636648841531015525916736261008005548694858841849504296077239118803435639513567248270515437421225130986045687918388760904969283659419248230400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G026082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (111511035499636648841531015525916736261008005548694858841849504296077239118803435639513567248270515437421225130986045687918388760904969283659419248230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1088974956051139148843076323495280627548906304186473230877436565391379288269564801167124680158891752318566651669785602421078015243212590660736516096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42380697681082140473636302751299418528594999463631596454819727257320191373987252215538439639327567710720456181815376933853670388154585297592322097404671523765627 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 111511035499636648841531015525916736261008005548694858841849504296077239118803435639513567248270515437421225130986045687918388760904969283659419248230400000000000) * (1088974956051139148843076323495280627548906304186473230877436565391379288269564801167124680158891752318566651669785602421078015243212590660736516096000000000000000000000 : Int) = (1095765840182657132982518837516003693893108440536352029977640426930253544547803715274934947681721814786651272905343618026866698786121639008123674431225494349018413612381 : Int) * 111511035499636648841531015525916736261008005548694858841849504296077239118803435639513567248270515437421225130986045687918388760904969283659419248230400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P04LogY) * q11EdgeS001G026082P04LogP6) / ((1 : Rat) - (q11EdgeS001G026082P04LogY ^ 2))))) + ((q11EdgeS001G026082P04LogUp - q11EdgeS001G026082P04LogDown) / q11EdgeS001G026082P04LogDown)) + ((q11EdgeS001G026082P04LogK : Rat) * L2.hi)) = N3.frac (1095765840182657132982518837516003693893108440536352029977640426930253544547803715274934947681721814786651272905343618026866698786121639008123674431225494349018413612381) (1088974956051139148843076323495280627548906304186473230877436565391379288269564801167124680158891752318566651669785602421078015243212590660736516096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1088974956051139148843076323495280627548906304186473230877436565391379288269564801167124680158891752318566651669785602421078015243212590660736516096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1106368217297 : Int) * 1088974956051139148843076323495280627548906304186473230877436565391379288269564801167124680158891752318566651669785602421078015243212590660736516096000000000000000000000 ≤ (1095765838552143549224745033443433330571725443896965976330552551059775773613517785926553578769862418027565175136970815298584888776348102933736079284140409004164342923939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423225990517102553178435821028053095236029155413534903980544468601537272340432424205288221166500110606239617947623666206309656977706952723347812595143850917637247729664 rfl
  have hInt115 : (1095765838552143549224745033443433330571725443896965976330552551059775773613517785926553578769862418027565175136970815298584888776348102933736079284140409004164342923939 : Int) * 1099511627776 < ((1106368217297 : Int)+1) * 1088974956051139148843076323495280627548906304186473230877436565391379288269564801167124680158891752318566651669785602421078015243212590660736516096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 665748965534036595664640502467227532312877148772938326896892096789842015929132376961836458992391641712327033722161936214768358265505637937388703500856149082362752270335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P04LogY) * q11EdgeS001G026082P04LogP6) / ((1 : Rat) - (q11EdgeS001G026082P04LogY ^ 2))))) + ((q11EdgeS001G026082P04LogK : Rat) * L2.lo))) = N3.frac (1106368217297) 1099511627776 := root129_rdn_cert (1106368217297 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1088974956051139148843076323495280627548906304186473230877436565391379288269564801167124680158891752318566651669785602421078015243212590660736516096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1106368218944 : Int)-1) * 1088974956051139148843076323495280627548906304186473230877436565391379288269564801167124680158891752318566651669785602421078015243212590660736516096000000000000000000000 < (1095765840182657132982518837516003693893108440536352029977640426930253544547803715274934947681721814786651272905343618026866698786121639008123674431225494349018413612381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739092918731253767318345555585684612236349983261048720183204697172011286688499626227751881054850069680992308060988836609567684927144487664642647671525418746269617094655 rfl
  have hInt119 : (1095765840182657132982518837516003693893108440536352029977640426930253544547803715274934947681721814786651272905343618026866698786121639008123674431225494349018413612381 : Int) * 1099511627776 ≤ (1106368218944 : Int) * 1088974956051139148843076323495280627548906304186473230877436565391379288269564801167124680158891752318566651669785602421078015243212590660736516096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349882037319885381524730767909596015312556320925424510694231868219368001581065174939372799104041682637574343608796765811510330316068102996093868424474581253730382905344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P04LogY) * q11EdgeS001G026082P04LogP6) / ((1 : Rat) - (q11EdgeS001G026082P04LogY ^ 2))))) + ((q11EdgeS001G026082P04LogUp - q11EdgeS001G026082P04LogDown) / q11EdgeS001G026082P04LogDown)) + ((q11EdgeS001G026082P04LogK : Rat) * L2.hi))) = N3.frac (1106368218944) 1099511627776 := root129_rup_cert (1106368218944 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G026082P04LogPositive.lo = N3.frac (1106368217297) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G026082P04LogPositive.hi = N3.frac (17287003421) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1106368217297 : Int) * 1099511627776 = (1106368217297 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P04LogY) * q11EdgeS001G026082P04LogP6) / ((1 : Rat) - (q11EdgeS001G026082P04LogY ^ 2))))) + ((q11EdgeS001G026082P04LogK : Rat) * L2.lo))) = q11EdgeS001G026082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1106368218944 : Int) * 17179869184 = (17287003421 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G026082P04LogY * q11EdgeS001G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P04LogY) * q11EdgeS001G026082P04LogP6) / ((1 : Rat) - (q11EdgeS001G026082P04LogY ^ 2))))) + ((q11EdgeS001G026082P04LogUp - q11EdgeS001G026082P04LogDown) / q11EdgeS001G026082P04LogDown)) + ((q11EdgeS001G026082P04LogK : Rat) * L2.hi))) = q11EdgeS001G026082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G026082P04LogValue : QI := ⟨((1106368217297 : Rat) / 1099511627776), ((17287003421 : Rat) / 17179869184)⟩
theorem q11EdgeS001G026082P04LogValue_exact : logI q11EdgeS001G026082P04LogArgument = q11EdgeS001G026082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082P04LogArgument q11EdgeS001G026082P04LogK q11EdgeS001G026082P04LogPositive q11EdgeS001G026082P04LogValue q11EdgeS001G026082P04LogK_exact q11EdgeS001G026082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P04LogArgument = N3.frac (68739026320029048001528295630116074793962361) (25130470502197057979084271764086584025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt7 : (0 : Int) * 25130470502197057979084271764086584025000000 < (68739026320029048001528295630116074793962361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68739026320029048001528295630116074793962360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P04LogPositive.lo = N3.frac (1106368217297) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G026082P04LogPositive.hi = N3.frac (17287003421) (17179869184) := rfl
  have hBridge11 : q11EdgeS001G026082P04LogValue.lo = N3.frac (1106368217297) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G026082P04LogValue.hi = N3.frac (17287003421) (17179869184) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1106368217297 : Int) * 1099511627776 = (1106368217297 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G026082P04LogPositive.lo = q11EdgeS001G026082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17287003421 : Int) * 17179869184 = (17287003421 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS001G026082P04LogPositive.hi = q11EdgeS001G026082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082P04AtanMagnitude : Rat := ((81883864645916931631 : Rat) / 5787253650000000000)
def q11EdgeS001G026082P04AtanReduced : Rat := ((5787253650000000000 : Rat) / 81883864645916931631)
def q11EdgeS001G026082P04AtanRatio : Rat := ((5787253650000000000 : Rat) / 81883864645916931631)
def q11EdgeS001G026082P04AtanDown : Rat := ((38854740849 : Rat) / 549755813888)
def q11EdgeS001G026082P04AtanUp : Rat := ((77709481699 : Rat) / 1099511627776)
def q11EdgeS001G026082P04AtanIndex : Nat := 0
theorem q11EdgeS001G026082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082P04AtanArgument = q11EdgeS001G026082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082P04AtanArgument = N3.frac (81883864645916931631) (5787253650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5787253650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5787253649999999999 rfl
  have hInt5 : (0 : Int) * 5787253650000000000 ≤ (81883864645916931631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81883864645916931631 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082P04AtanMagnitude = N3.frac (81883864645916931631) (5787253650000000000) := rfl
  have hInt8 : (5787253650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5787253650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (81883864645916931631 : Int) * 5787253650000000000 = (81883864645916931631 : Int) * 5787253650000000000 := rfl
  have hBridge11 : q11EdgeS001G026082P04AtanArgument = q11EdgeS001G026082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082P04AtanMagnitude = q11EdgeS001G026082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G026082P04AtanMagnitude = N3.frac (81883864645916931631) (5787253650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5787253650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5787253649999999999 rfl
  have hInt5 : (1 : Int) * 5787253650000000000 < (81883864645916931631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76096610995916931630 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5787253650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81883864645916931631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (81883864645916931631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5787253650000000000 * (81883864645916931631 : Int) = (5787253650000000000 : Int) * 1 * (81883864645916931631 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082P04AtanMagnitude) = N3.frac (5787253650000000000) (81883864645916931631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082P04AtanReduced = N3.frac (5787253650000000000) (81883864645916931631) := rfl
  have hInt14 : (81883864645916931631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (81883864645916931631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5787253650000000000 : Int) * 81883864645916931631 = (5787253650000000000 : Int) * 81883864645916931631 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082P04AtanMagnitude) = q11EdgeS001G026082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082P04AtanIndex_exact : atIdx q11EdgeS001G026082P04AtanReduced = q11EdgeS001G026082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G026082P04AtanReduced = N3.frac (5787253650000000000) (81883864645916931631) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (81883864645916931631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81883864645916931630 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5787253650000000000 : Int) * 8 < (1 : Int) * 81883864645916931631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35585835445916931630 rfl
  have hBridge13 : q11EdgeS001G026082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082P04AtanIndex]
theorem q11EdgeS001G026082P04AtanRatio_exact : (q11EdgeS001G026082P04AtanReduced - (q11EdgeS001G026082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082P04AtanReduced * ((q11EdgeS001G026082P04AtanIndex : Rat) / 4)) = q11EdgeS001G026082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G026082P04AtanReduced = N3.frac (5787253650000000000) (81883864645916931631) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (81883864645916931631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81883864645916931631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5787253650000000000 : Int) * 1 - (0 : Int) * 81883864645916931631) * (81883864645916931631 : Int) = (5787253650000000000 : Int) * 81883864645916931631 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082P04AtanReduced - ((q11EdgeS001G026082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (5787253650000000000) (81883864645916931631) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (81883864645916931631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5787253650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 81883864645916931631 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082P04AtanReduced * ((q11EdgeS001G026082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082P04AtanReduced * ((q11EdgeS001G026082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (81883864645916931631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81883864645916931631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5787253650000000000 : Int) * 1 * (81883864645916931631 : Int) = (5787253650000000000 : Int) * 81883864645916931631 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P04AtanReduced - ((q11EdgeS001G026082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P04AtanReduced * ((q11EdgeS001G026082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5787253650000000000) (81883864645916931631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082P04AtanRatio = N3.frac (5787253650000000000) (81883864645916931631) := rfl
  have hInt35 : (81883864645916931631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (81883864645916931631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5787253650000000000 : Int) * 81883864645916931631 = (5787253650000000000 : Int) * 81883864645916931631 := rfl
  have hBridge38 : ((q11EdgeS001G026082P04AtanReduced - ((q11EdgeS001G026082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P04AtanReduced * ((q11EdgeS001G026082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082P04AtanDown_exact : rdn q11EdgeS001G026082P04AtanRatio = q11EdgeS001G026082P04AtanDown := by
  have hBridge1 : q11EdgeS001G026082P04AtanRatio = N3.frac (5787253650000000000) (81883864645916931631) := rfl
  have hInt2 : 0 < (81883864645916931631 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77709481698 : Int) * 81883864645916931631 ≤ (5787253650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 706333392488210562 rfl
  have hInt4 : (5787253650000000000 : Int) * 1099511627776 < ((77709481698 : Int)+1) * 81883864645916931631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81177531253428721068 rfl
  have hBridge5 : (rdn q11EdgeS001G026082P04AtanRatio) = N3.frac (77709481698) 1099511627776 := root129_rdn_cert (77709481698 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77709481698 : Int) * 549755813888 = (38854740849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082P04AtanRatio) = q11EdgeS001G026082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082P04AtanUp_exact : rup q11EdgeS001G026082P04AtanRatio = q11EdgeS001G026082P04AtanUp := by
  have hBridge1 : q11EdgeS001G026082P04AtanRatio = N3.frac (5787253650000000000) (81883864645916931631) := rfl
  have hInt2 : 0 < (81883864645916931631 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77709481699 : Int)-1) * 81883864645916931631 < (5787253650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 706333392488210561 rfl
  have hInt4 : (5787253650000000000 : Int) * 1099511627776 ≤ (77709481699 : Int) * 81883864645916931631 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81177531253428721069 rfl
  have hBridge5 : (rup q11EdgeS001G026082P04AtanRatio) = N3.frac (77709481699) 1099511627776 := root129_rup_cert (77709481699 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P04AtanUp = N3.frac (77709481699) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77709481699 : Int) * 1099511627776 = (77709481699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082P04AtanRatio) = q11EdgeS001G026082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082P04AtanH0 : Rat := ((969253721487150981422207306280967245660635094925633408689123411038344108773129704887875234539666561365134875428137305533 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G026082P04AtanH1 : Rat := ((3202730850034628815088405548942916542179603226047714435630745292680756250334777611533208061625321 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G026082P04AtanH2 : Rat := ((2118182667271226033937847142588441051993951154179917525946198639123906813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G026082P04AtanH3 : Rat := ((1000894634539230436819757103664766024329398438471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G026082P04AtanH4 : Rat := ((3310958785962243687274775 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G026082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P04AtanP1 : Rat := ((1509690886442949240801 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G026082P04AtanP2 : Rat := ((2279166572608897859791982109298182283121601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G026082P04AtanP3 : Rat := ((3440837003353065444428989795174733868295957104666507999313642401 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G026082P04AtanP4 : Rat := ((5194600265697790479971213597928191183169955651660891319099592000840628616604952803201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G026082P04AtanP5 : Rat := ((7842240679838076961905615886757873171234138587436952171537202794485737068680494508973460072400319712604001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G026082P04AtanP6 : Rat := ((11839359283643703300468471794343070370613820708022088752506040189604600608523931469965206124774706234532207747282502753705044801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G026082P04AtanH6_exact : hsum (-q11EdgeS001G026082P04AtanDown ^ 2) 6 0 = q11EdgeS001G026082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge8 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (-1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082P04AtanH5_exact : hsum (-q11EdgeS001G026082P04AtanDown ^ 2) 5 1 = q11EdgeS001G026082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge8 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (-1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1509690886442949240801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH6)) = q11EdgeS001G026082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P04AtanDown ^ 2) 5 0 q11EdgeS001G026082P04AtanH6 q11EdgeS001G026082P04AtanH5 q11EdgeS001G026082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e738941956f42a73 : q11EdgeS001G026082P04AtanH4 = N3.frac (3310958785962243687274775) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanH4_exact : hsum (-q11EdgeS001G026082P04AtanDown ^ 2) 4 2 = q11EdgeS001G026082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge8 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (-1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P04AtanH4 = N3.frac (3310958785962243687274775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e738941956f42a73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1509690886442949240801 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1509690886442949240801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH5) = N3.frac (-1509690886442949240801) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1509690886442949240801 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310958785962243687274775 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH5)) = N3.frac (3310958785962243687274775) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310958785962243687274775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310958785962243687274775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH5)) = q11EdgeS001G026082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P04AtanDown ^ 2) 4 1 q11EdgeS001G026082P04AtanH5 q11EdgeS001G026082P04AtanH4 q11EdgeS001G026082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ffe30aadd2ed363f : q11EdgeS001G026082P04AtanH3 = N3.frac (1000894634539230436819757103664766024329398438471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanH3_exact : hsum (-q11EdgeS001G026082P04AtanDown ^ 2) 3 3 = q11EdgeS001G026082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge8 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (-1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P04AtanH3 = N3.frac (1000894634539230436819757103664766024329398438471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ffe30aadd2ed363f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P04AtanH4 = N3.frac (3310958785962243687274775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e738941956f42a73
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1509690886442949240801 : Int) * (3310958785962243687274775 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-555391589395045635039459832525507383436454975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH4) = N3.frac (-555391589395045635039459832525507383436454975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-555391589395045635039459832525507383436454975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000894634539230436819757103664766024329398438471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH4)) = N3.frac (1000894634539230436819757103664766024329398438471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000894634539230436819757103664766024329398438471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000894634539230436819757103664766024329398438471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH4)) = q11EdgeS001G026082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P04AtanDown ^ 2) 3 2 q11EdgeS001G026082P04AtanH4 q11EdgeS001G026082P04AtanH3 q11EdgeS001G026082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9fc6692f75c87162 : q11EdgeS001G026082P04AtanH2 = N3.frac (2118182667271226033937847142588441051993951154179917525946198639123906813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanH2_exact : hsum (-q11EdgeS001G026082P04AtanDown ^ 2) 2 4 = q11EdgeS001G026082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge8 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (-1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P04AtanH2 = N3.frac (2118182667271226033937847142588441051993951154179917525946198639123906813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9fc6692f75c87162
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P04AtanH3 = N3.frac (1000894634539230436819757103664766024329398438471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ffe30aadd2ed363f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1509690886442949240801 : Int) * (1000894634539230436819757103664766024329398438471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1511041508053522518411532598576557472198081849712306608771764361255271 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH3) = N3.frac (-1511041508053522518411532598576557472198081849712306608771764361255271) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1511041508053522518411532598576557472198081849712306608771764361255271 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2118182667271226033937847142588441051993951154179917525946198639123906813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH3)) = N3.frac (2118182667271226033937847142588441051993951154179917525946198639123906813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2118182667271226033937847142588441051993951154179917525946198639123906813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2118182667271226033937847142588441051993951154179917525946198639123906813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH3)) = q11EdgeS001G026082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P04AtanDown ^ 2) 2 3 q11EdgeS001G026082P04AtanH3 q11EdgeS001G026082P04AtanH2 q11EdgeS001G026082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f74b512fde3a5e32 : q11EdgeS001G026082P04AtanH1 = N3.frac (3202730850034628815088405548942916542179603226047714435630745292680756250334777611533208061625321) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanH1_exact : hsum (-q11EdgeS001G026082P04AtanDown ^ 2) 1 5 = q11EdgeS001G026082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge8 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (-1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P04AtanH1 = N3.frac (3202730850034628815088405548942916542179603226047714435630745292680756250334777611533208061625321) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f74b512fde3a5e32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P04AtanH2 = N3.frac (2118182667271226033937847142588441051993951154179917525946198639123906813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9fc6692f75c87162
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1509690886442949240801 : Int) * (2118182667271226033937847142588441051993951154179917525946198639123906813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3197801068600787837827521283712147557373457342573464724140916777709628046671280216587421477213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH2) = N3.frac (-3197801068600787837827521283712147557373457342573464724140916777709628046671280216587421477213) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3197801068600787837827521283712147557373457342573464724140916777709628046671280216587421477213 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3202730850034628815088405548942916542179603226047714435630745292680756250334777611533208061625321 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH2)) = N3.frac (3202730850034628815088405548942916542179603226047714435630745292680756250334777611533208061625321) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3202730850034628815088405548942916542179603226047714435630745292680756250334777611533208061625321 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3202730850034628815088405548942916542179603226047714435630745292680756250334777611533208061625321 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH2)) = q11EdgeS001G026082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P04AtanDown ^ 2) 1 4 q11EdgeS001G026082P04AtanH2 q11EdgeS001G026082P04AtanH1 q11EdgeS001G026082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bad75cd10de066dd : q11EdgeS001G026082P04AtanH0 = N3.frac (969253721487150981422207306280967245660635094925633408689123411038344108773129704887875234539666561365134875428137305533) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanH0_exact : hsum (-q11EdgeS001G026082P04AtanDown ^ 2) 0 6 = q11EdgeS001G026082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge8 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (-1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P04AtanH0 = N3.frac (969253721487150981422207306280967245660635094925633408689123411038344108773129704887875234539666561365134875428137305533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bad75cd10de066dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P04AtanH1 = N3.frac (3202730850034628815088405548942916542179603226047714435630745292680756250334777611533208061625321) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f74b512fde3a5e32
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1509690886442949240801 : Int) * (3202730850034628815088405548942916542179603226047714435630745292680756250334777611533208061625321 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1611711192008986368348241786571398496529680698635197209122538442270475676561564577372285980697760024340438253022640707 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH1) = N3.frac (-1611711192008986368348241786571398496529680698635197209122538442270475676561564577372285980697760024340438253022640707) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1611711192008986368348241786571398496529680698635197209122538442270475676561564577372285980697760024340438253022640707 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969253721487150981422207306280967245660635094925633408689123411038344108773129704887875234539666561365134875428137305533 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH1)) = N3.frac (969253721487150981422207306280967245660635094925633408689123411038344108773129704887875234539666561365134875428137305533) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969253721487150981422207306280967245660635094925633408689123411038344108773129704887875234539666561365134875428137305533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969253721487150981422207306280967245660635094925633408689123411038344108773129704887875234539666561365134875428137305533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P04AtanDown ^ 2)) * q11EdgeS001G026082P04AtanH1)) = q11EdgeS001G026082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P04AtanDown ^ 2) 0 5 q11EdgeS001G026082P04AtanH1 q11EdgeS001G026082P04AtanH0 q11EdgeS001G026082P04AtanH1_exact hBridge33
theorem q11EdgeS001G026082P04AtanP0_exact : (q11EdgeS001G026082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G026082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b4f1ed8c67100c1 : q11EdgeS001G026082P04AtanP1 = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanP1_exact : (q11EdgeS001G026082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G026082P04AtanP1 = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2b4f1ed8c67100c1
  have hBridge2 : q11EdgeS001G026082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge10 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1509690886442949240801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P04AtanP0 * (q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1509690886442949240801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1509690886442949240801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P04AtanP0 * (q11EdgeS001G026082P04AtanDown ^ 2)) = q11EdgeS001G026082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P04AtanDown ^ 2) 0 q11EdgeS001G026082P04AtanP0 q11EdgeS001G026082P04AtanP1 q11EdgeS001G026082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_59d90b0f8f73b733 : q11EdgeS001G026082P04AtanP2 = N3.frac (2279166572608897859791982109298182283121601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanP2_exact : (q11EdgeS001G026082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G026082P04AtanP2 = N3.frac (2279166572608897859791982109298182283121601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_59d90b0f8f73b733
  have hBridge2 : q11EdgeS001G026082P04AtanP1 = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2b4f1ed8c67100c1
  have hBridge3 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge10 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1509690886442949240801 : Int) * (1509690886442949240801 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2279166572608897859791982109298182283121601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P04AtanP1 * (q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (2279166572608897859791982109298182283121601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2279166572608897859791982109298182283121601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2279166572608897859791982109298182283121601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P04AtanP1 * (q11EdgeS001G026082P04AtanDown ^ 2)) = q11EdgeS001G026082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P04AtanDown ^ 2) 1 q11EdgeS001G026082P04AtanP1 q11EdgeS001G026082P04AtanP2 q11EdgeS001G026082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_42381f0891f89585 : q11EdgeS001G026082P04AtanP3 = N3.frac (3440837003353065444428989795174733868295957104666507999313642401) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanP3_exact : (q11EdgeS001G026082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G026082P04AtanP3 = N3.frac (3440837003353065444428989795174733868295957104666507999313642401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_42381f0891f89585
  have hBridge2 : q11EdgeS001G026082P04AtanP2 = N3.frac (2279166572608897859791982109298182283121601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_59d90b0f8f73b733
  have hBridge3 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge10 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2279166572608897859791982109298182283121601 : Int) * (1509690886442949240801 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3440837003353065444428989795174733868295957104666507999313642401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P04AtanP2 * (q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (3440837003353065444428989795174733868295957104666507999313642401) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3440837003353065444428989795174733868295957104666507999313642401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3440837003353065444428989795174733868295957104666507999313642401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P04AtanP2 * (q11EdgeS001G026082P04AtanDown ^ 2)) = q11EdgeS001G026082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P04AtanDown ^ 2) 2 q11EdgeS001G026082P04AtanP2 q11EdgeS001G026082P04AtanP3 q11EdgeS001G026082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fbdc6afe98cda9e8 : q11EdgeS001G026082P04AtanP4 = N3.frac (5194600265697790479971213597928191183169955651660891319099592000840628616604952803201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanP4_exact : (q11EdgeS001G026082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G026082P04AtanP4 = N3.frac (5194600265697790479971213597928191183169955651660891319099592000840628616604952803201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fbdc6afe98cda9e8
  have hBridge2 : q11EdgeS001G026082P04AtanP3 = N3.frac (3440837003353065444428989795174733868295957104666507999313642401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_42381f0891f89585
  have hBridge3 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge10 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3440837003353065444428989795174733868295957104666507999313642401 : Int) * (1509690886442949240801 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5194600265697790479971213597928191183169955651660891319099592000840628616604952803201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P04AtanP3 * (q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (5194600265697790479971213597928191183169955651660891319099592000840628616604952803201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5194600265697790479971213597928191183169955651660891319099592000840628616604952803201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5194600265697790479971213597928191183169955651660891319099592000840628616604952803201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P04AtanP3 * (q11EdgeS001G026082P04AtanDown ^ 2)) = q11EdgeS001G026082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P04AtanDown ^ 2) 3 q11EdgeS001G026082P04AtanP3 q11EdgeS001G026082P04AtanP4 q11EdgeS001G026082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_290664a1da4346c7 : q11EdgeS001G026082P04AtanP5 = N3.frac (7842240679838076961905615886757873171234138587436952171537202794485737068680494508973460072400319712604001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanP5_exact : (q11EdgeS001G026082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G026082P04AtanP5 = N3.frac (7842240679838076961905615886757873171234138587436952171537202794485737068680494508973460072400319712604001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_290664a1da4346c7
  have hBridge2 : q11EdgeS001G026082P04AtanP4 = N3.frac (5194600265697790479971213597928191183169955651660891319099592000840628616604952803201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fbdc6afe98cda9e8
  have hBridge3 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge10 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5194600265697790479971213597928191183169955651660891319099592000840628616604952803201 : Int) * (1509690886442949240801 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7842240679838076961905615886757873171234138587436952171537202794485737068680494508973460072400319712604001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P04AtanP4 * (q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (7842240679838076961905615886757873171234138587436952171537202794485737068680494508973460072400319712604001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7842240679838076961905615886757873171234138587436952171537202794485737068680494508973460072400319712604001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7842240679838076961905615886757873171234138587436952171537202794485737068680494508973460072400319712604001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P04AtanP4 * (q11EdgeS001G026082P04AtanDown ^ 2)) = q11EdgeS001G026082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P04AtanDown ^ 2) 4 q11EdgeS001G026082P04AtanP4 q11EdgeS001G026082P04AtanP5 q11EdgeS001G026082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5cccc18dc7d022d1 : q11EdgeS001G026082P04AtanP6 = N3.frac (11839359283643703300468471794343070370613820708022088752506040189604600608523931469965206124774706234532207747282502753705044801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanP6_exact : (q11EdgeS001G026082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G026082P04AtanP6 = N3.frac (11839359283643703300468471794343070370613820708022088752506040189604600608523931469965206124774706234532207747282502753705044801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5cccc18dc7d022d1
  have hBridge2 : q11EdgeS001G026082P04AtanP5 = N3.frac (7842240679838076961905615886757873171234138587436952171537202794485737068680494508973460072400319712604001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_290664a1da4346c7
  have hBridge3 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38854740849 : Int) * (38854740849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1509690886442949240801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P04AtanDown ^ 2) = (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanDown) := pow_two q11EdgeS001G026082P04AtanDown
  have hBridge10 : (q11EdgeS001G026082P04AtanDown ^ 2) = N3.frac (1509690886442949240801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7842240679838076961905615886757873171234138587436952171537202794485737068680494508973460072400319712604001 : Int) * (1509690886442949240801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (11839359283643703300468471794343070370613820708022088752506040189604600608523931469965206124774706234532207747282502753705044801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P04AtanP5 * (q11EdgeS001G026082P04AtanDown ^ 2)) = N3.frac (11839359283643703300468471794343070370613820708022088752506040189604600608523931469965206124774706234532207747282502753705044801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11839359283643703300468471794343070370613820708022088752506040189604600608523931469965206124774706234532207747282502753705044801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (11839359283643703300468471794343070370613820708022088752506040189604600608523931469965206124774706234532207747282502753705044801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P04AtanP5 * (q11EdgeS001G026082P04AtanDown ^ 2)) = q11EdgeS001G026082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P04AtanDown ^ 2) 5 q11EdgeS001G026082P04AtanP5 q11EdgeS001G026082P04AtanP6 q11EdgeS001G026082P04AtanP5_exact hBridge19
def q11EdgeS001G026082P04AtanSeries : QI := ⟨((147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359 : Rat) / (5005 * 2 ^ 507)), ((147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G026082P04AtanShifted : QI := ⟨((147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359 : Rat) / (5005 * 2 ^ 507)), ((147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G026082P04AtanPositive : QI := ⟨((60007001068350219451711163115452338749148733815335128449128442051154930544084801262221201772577137752816097707765038093249155067166573268681476165672573621416432480827219 : Rat) / (95462799072265625 * 2 ^ 507)), ((60007001068386604486114783679254130307007907881094000807140609892890958466943929970970398374832276182751756190331024150594753265582709108163911111040840727682996314818733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G026082P04AtanValue : QI := ⟨((412382087047 : Rat) / 274877906944), ((824764174095 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2512afaa73b223aa : q11EdgeS001G026082P04AtanSeries.lo = N3.frac (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6aafeed1fc118218 : q11EdgeS001G026082P04AtanSeries.hi = N3.frac (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanSeries_exact : atser q11EdgeS001G026082P04AtanRatio = q11EdgeS001G026082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082P04AtanRatio q11EdgeS001G026082P04AtanDown q11EdgeS001G026082P04AtanUp q11EdgeS001G026082P04AtanH0 q11EdgeS001G026082P04AtanP6 q11EdgeS001G026082P04AtanSeries
    q11EdgeS001G026082P04AtanDown_exact q11EdgeS001G026082P04AtanUp_exact q11EdgeS001G026082P04AtanH0_exact q11EdgeS001G026082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P04AtanDown = N3.frac (38854740849) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G026082P04AtanUp = N3.frac (77709481699) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082P04AtanH0 = N3.frac (969253721487150981422207306280967245660635094925633408689123411038344108773129704887875234539666561365134875428137305533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bad75cd10de066dd
  have hBridge7 : q11EdgeS001G026082P04AtanP6 = N3.frac (11839359283643703300468471794343070370613820708022088752506040189604600608523931469965206124774706234532207747282502753705044801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5cccc18dc7d022d1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (38854740849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38854740849 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (38854740849 : Int) * (969253721487150981422207306280967245660635094925633408689123411038344108773129704887875234539666561365134875428137305533 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (37660102165312074266495878339101352311201296414090001021792394940873766348465822018082240840283838052713271248692172929273848817517 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanH0) = N3.frac (37660102165312074266495878339101352311201296414090001021792394940873766348465822018082240840283838052713271248692172929273848817517) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38854740849 : Int) * (11839359283643703300468471794343070370613820708022088752506040189604600608523931469965206124774706234532207747282502753705044801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (460015236784178376190348451864266023449170388667947953846299890874265580422345057680133711024988769252853546764491728487338390326789776049 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanP6) = N3.frac (460015236784178376190348451864266023449170388667947953846299890874265580422345057680133711024988769252853546764491728487338390326789776049) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (460015236784178376190348451864266023449170388667947953846299890874265580422345057680133711024988769252853546764491728487338390326789776049 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (460015236784178376190348451864266023449170388667947953846299890874265580422345057680133711024988769252853546764491728487338390326789776049 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanP6) / (13 : Rat)) = N3.frac (460015236784178376190348451864266023449170388667947953846299890874265580422345057680133711024988769252853546764491728487338390326789776049) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((37660102165312074266495878339101352311201296414090001021792394940873766348465822018082240840283838052713271248692172929273848817517 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (460015236784178376190348451864266023449170388667947953846299890874265580422345057680133711024988769252853546764491728487338390326789776049 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanH0) - ((q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanP6) / (13 : Rat))) = N3.frac (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((37660102165312074266495878339101352311201296414090001021792394940873766348465822018082240840283838052713271248692172929273848817517 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (460015236784178376190348451864266023449170388667947953846299890874265580422345057680133711024988769252853546764491728487338390326789776049 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (147966877100154530536758416234984755040686206431289071292206167296180340996925393692660262340804293473898342524713679778391572851140827726701305500493655089 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanH0) + ((q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanP6) / (13 : Rat))) = N3.frac (147966877100154530536758416234984755040686206431289071292206167296180340996925393692660262340804293473898342524713679778391572851140827726701305500493655089) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((77709481699 : Int) * 549755813888 - (38854740849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G026082P04AtanUp - q11EdgeS001G026082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((147966877100154530536758416234984755040686206431289071292206167296180340996925393692660262340804293473898342524713679778391572851140827726701305500493655089 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanH0) + ((q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P04AtanUp - q11EdgeS001G026082P04AtanDown)) = N3.frac (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082P04AtanSeries.lo = N3.frac (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2512afaa73b223aa
  have hBridge52 : q11EdgeS001G026082P04AtanSeries.hi = N3.frac (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6aafeed1fc118218
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanH0) - ((q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanP6) / (13 : Rat))) = q11EdgeS001G026082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanH0) + ((q11EdgeS001G026082P04AtanDown * q11EdgeS001G026082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P04AtanUp - q11EdgeS001G026082P04AtanDown)) = q11EdgeS001G026082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_58581d62aa6168b8 : q11EdgeS001G026082P04AtanShifted.lo = N3.frac (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ba54113e7448777 : q11EdgeS001G026082P04AtanShifted.hi = N3.frac (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanShifted_exact : atanS q11EdgeS001G026082P04AtanReduced = q11EdgeS001G026082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082P04AtanReduced q11EdgeS001G026082P04AtanRatio q11EdgeS001G026082P04AtanIndex q11EdgeS001G026082P04AtanSeries q11EdgeS001G026082P04AtanShifted
    q11EdgeS001G026082P04AtanIndex_exact q11EdgeS001G026082P04AtanRatio_exact q11EdgeS001G026082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P04AtanSeries.lo = N3.frac (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2512afaa73b223aa
  have hBridge5 : q11EdgeS001G026082P04AtanSeries.hi = N3.frac (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6aafeed1fc118218
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082P04AtanSeries.lo) = N3.frac (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082P04AtanSeries.hi) = N3.frac (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082P04AtanShifted.lo = N3.frac (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58581d62aa6168b8
  have hBridge17 : q11EdgeS001G026082P04AtanShifted.hi = N3.frac (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ba54113e7448777
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082P04AtanSeries.lo) = q11EdgeS001G026082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082P04AtanSeries.hi) = q11EdgeS001G026082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_913a01dcf3e43c76 : q11EdgeS001G026082P04AtanPositive.lo = N3.frac (60007001068350219451711163115452338749148733815335128449128442051154930544084801262221201772577137752816097707765038093249155067166573268681476165672573621416432480827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f3a532d4e2b9a41 : q11EdgeS001G026082P04AtanPositive.hi = N3.frac (60007001068386604486114783679254130307007907881094000807140609892890958466943929970970398374832276182751756190331024150594753265582709108163911111040840727682996314818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P04AtanPositive_exact : atanP q11EdgeS001G026082P04AtanMagnitude = q11EdgeS001G026082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082P04AtanMagnitude q11EdgeS001G026082P04AtanReduced q11EdgeS001G026082P04AtanShifted q11EdgeS001G026082P04AtanPositive
    q11EdgeS001G026082P04AtanReduced_exact q11EdgeS001G026082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P04AtanMagnitude = N3.frac (81883864645916931631) (5787253650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5787253650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5787253649999999999 rfl
  have hInt7 : (1 : Int) * 5787253650000000000 < (81883864645916931631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76096610995916931630 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082P04AtanShifted.lo = N3.frac (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58581d62aa6168b8
  have hBridge24 : q11EdgeS001G026082P04AtanShifted.hi = N3.frac (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ba54113e7448777
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (147966877102061800006281309437873536063039086968431616910374890515180594974333228843147680178780627952149413974378588688335742791032394757740714419922119729 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60007001068350219451711163115452338749148733815335128449128442051154930544084801262221201772577137752816097707765038093249155067166573268681476165672573621416432480827219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P04AtanShifted.hi) = N3.frac (60007001068350219451711163115452338749148733815335128449128442051154930544084801262221201772577137752816097707765038093249155067166573268681476165672573621416432480827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (147966877100154176325026092417635088472378270946451015431006892976255879346009420508163337135109879770940853283361355081160564192509892476140753872366097359 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60007001068386604486114783679254130307007907881094000807140609892890958466943929970970398374832276182751756190331024150594753265582709108163911111040840727682996314818733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P04AtanShifted.lo) = N3.frac (60007001068386604486114783679254130307007907881094000807140609892890958466943929970970398374832276182751756190331024150594753265582709108163911111040840727682996314818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082P04AtanPositive.lo = N3.frac (60007001068350219451711163115452338749148733815335128449128442051154930544084801262221201772577137752816097707765038093249155067166573268681476165672573621416432480827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_913a01dcf3e43c76
  have hBridge46 : q11EdgeS001G026082P04AtanPositive.hi = N3.frac (60007001068386604486114783679254130307007907881094000807140609892890958466943929970970398374832276182751756190331024150594753265582709108163911111040840727682996314818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f3a532d4e2b9a41
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60007001068350219451711163115452338749148733815335128449128442051154930544084801262221201772577137752816097707765038093249155067166573268681476165672573621416432480827219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60007001068350219451711163115452338749148733815335128449128442051154930544084801262221201772577137752816097707765038093249155067166573268681476165672573621416432480827219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P04AtanShifted.hi) = q11EdgeS001G026082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60007001068386604486114783679254130307007907881094000807140609892890958466943929970970398374832276182751756190331024150594753265582709108163911111040840727682996314818733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60007001068386604486114783679254130307007907881094000807140609892890958466943929970970398374832276182751756190331024150594753265582709108163911111040840727682996314818733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P04AtanShifted.lo) = q11EdgeS001G026082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082P04AtanValue_exact : atanI q11EdgeS001G026082P04AtanArgument = q11EdgeS001G026082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082P04AtanArgument q11EdgeS001G026082P04AtanMagnitude q11EdgeS001G026082P04AtanPositive q11EdgeS001G026082P04AtanValue
    q11EdgeS001G026082P04AtanMagnitude_exact q11EdgeS001G026082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P04AtanArgument = N3.frac (81883864645916931631) (5787253650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5787253650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5787253649999999999 rfl
  have hInt7 : (0 : Int) * 5787253650000000000 ≤ (81883864645916931631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81883864645916931631 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P04AtanPositive.lo = N3.frac (60007001068350219451711163115452338749148733815335128449128442051154930544084801262221201772577137752816097707765038093249155067166573268681476165672573621416432480827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_913a01dcf3e43c76
  have hBridge10 : q11EdgeS001G026082P04AtanPositive.hi = N3.frac (60007001068386604486114783679254130307007907881094000807140609892890958466943929970970398374832276182751756190331024150594753265582709108163911111040840727682996314818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f3a532d4e2b9a41
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1649528348188 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60007001068350219451711163115452338749148733815335128449128442051154930544084801262221201772577137752816097707765038093249155067166573268681476165672573621416432480827219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17174671980191160862530918362522434606748338984617613838374387679462247624054458540035466758368121023235955008292543930508341251158708252010727342454451749133473697234944 rfl
  have hInt13 : (60007001068350219451711163115452338749148733815335128449128442051154930544084801262221201772577137752816097707765038093249155067166573268681476165672573621416432480827219 : Int) * 1099511627776 < ((1649528348188 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22823667845297584399715210623371446635547299297720128523353818612825715391095434397441991278963788904840675494779814847326454571624876689961707424598348250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G026082P04AtanPositive.lo) = N3.frac (1649528348188) 1099511627776 := root129_rdn_cert (1649528348188 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1649528348190 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60007001068386604486114783679254130307007907881094000807140609892890958466943929970970398374832276182751756190331024150594753265582709108163911111040840727682996314818733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17182100558513023093859488183423916181914511774449970758346992554603051106826734680353696279804996207708771747799342081652087321639419451927290362908423023354471207927807 rfl
  have hInt17 : (60007001068386604486114783679254130307007907881094000807140609892890958466943929970970398374832276182751756190331024150594753265582709108163911111040840727682996314818733 : Int) * 1099511627776 ≤ (1649528348190 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22816239266975722168386640802469965060381126507887771603381213737684911908323158257123761757526913720367858755273016696182708501144165490045144404144376976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G026082P04AtanPositive.hi) = N3.frac (1649528348190) 1099511627776 := root129_rup_cert (1649528348190 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082P04AtanValue.lo = N3.frac (412382087047) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G026082P04AtanValue.hi = N3.frac (824764174095) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649528348188 : Int) * 274877906944 = (412382087047 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082P04AtanPositive.lo) = q11EdgeS001G026082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649528348190 : Int) * 549755813888 = (824764174095 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082P04AtanPositive.hi) = q11EdgeS001G026082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082P04 : EV := ⟨⟨((-708973631945 : Rat) / 1099511627776), ((-708973630585 : Rat) / 1099511627776)⟩, ⟨((1106368217297 : Rat) / 2199023255552), ((17287003421 : Rat) / 34359738368)⟩, ⟨((412382087047 : Rat) / 274877906944), ((824764174095 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G026082P04AtU_exact : edge q11EdgeS001G026082P04U q11EdgeS001G026082Y = q11EdgeS001G026082P04 := by
  refine q11Edge082_exact q11EdgeS001G026082P04U q11EdgeS001G026082Y q11EdgeS001G026082P04LogArgument q11EdgeS001G026082P04AtanArgument q11EdgeS001G026082P04LogValue q11EdgeS001G026082P04AtanValue q11EdgeS001G026082P04
    q11EdgeS001G026082P04LogArgument_exact q11EdgeS001G026082P04AtanArgument_exact q11EdgeS001G026082P04LogValue_exact q11EdgeS001G026082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P04U = N3.frac (8270270329237610094731) (5013030071942223845000) := rfl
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
  have hInt18 : (0 : Int) * 5013030071942223845000 ≤ (8270270329237610094731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8270270329237610094731 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082P04LogValue.lo = N3.frac (1106368217297) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G026082P04LogValue.hi = N3.frac (17287003421) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1106368217297 : Int) * (2199023255552 : Int) = (1106368217297 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.lo) = N3.frac (1106368217297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (17287003421 : Int) * (34359738368 : Int) = (17287003421 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.hi) = N3.frac (17287003421) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082P04AtanValue.lo = N3.frac (412382087047) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G026082P04AtanValue.hi = N3.frac (824764174095) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1106368217297 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1092655038255 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1092655038255) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2204753941796493170256524607488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8270270329237610094731 : Int) * (-1092655038255 : Int) * (2204753941796493170256524607488000 : Int) = (-1807310508594462460608614995786881 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1807310508594462460608614995786881) (2204753941796493170256524607488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2153080021285637861578637312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (412382087047 : Int) * (2153080021285637861578637312 : Int) = (376628958725303461916484375 : Int) * 1002606014388444769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082P04AtanValue.lo) = N3.frac (376628958725303461916484375) (2153080021285637861578637312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2204753941796493170256524607488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2153080021285637861578637312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2204753941796493170256524607488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1807310508594462460608614995786881 : Int) * 2153080021285637861578637312 + (376628958725303461916484375 : Int) * 2204753941796493170256524607488000) * (2204753941796493170256524607488000 : Int) = (-1421642454859751715606134995786881 : Int) * 2204753941796493170256524607488000 * 2153080021285637861578637312 := rfl
  have hBridge57 : ((q11EdgeS001G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P04AtanValue.lo)) = N3.frac (-1421642454859751715606134995786881) (2204753941796493170256524607488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((17287003421 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-17072734947 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.hi) - (1 : Rat)) = N3.frac (-17072734947) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172246401702851028926290984960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8270270329237610094731 : Int) * (-17072734947 : Int) * (172246401702851028926290984960000 : Int) = (-141196133271112141731073924264257 : Int) * 5013030071942223845000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS001G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.hi) - (1 : Rat))) = N3.frac (-141196133271112141731073924264257) (172246401702851028926290984960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (824764174095 : Int) * (4306160042571275723157274624 : Int) = (753257917451520224799609375 : Int) * 1002606014388444769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082P04AtanValue.hi) = N3.frac (753257917451520224799609375) (4306160042571275723157274624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172246401702851028926290984960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172246401702851028926290984960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-141196133271112141731073924264257 : Int) * 4306160042571275723157274624 + (753257917451520224799609375 : Int) * 172246401702851028926290984960000) * (172246401702851028926290984960000 : Int) = (-111065816573051332739089549264257 : Int) * 172246401702851028926290984960000 * 4306160042571275723157274624 := rfl
  have hBridge77 : ((q11EdgeS001G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P04AtanValue.hi)) = N3.frac (-111065816573051332739089549264257) (172246401702851028926290984960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2204753941796493170256524607488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-708973631945 : Int) * 2204753941796493170256524607488000 ≤ (-1421642454859751715606134995786881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2200690367845386594400472708153344 rfl
  have hInt80 : (-1421642454859751715606134995786881 : Int) * 1099511627776 < ((-708973631945 : Int)+1) * 2204753941796493170256524607488000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4063573951106575856051899334655 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P04AtanValue.lo))) = N3.frac (-708973631945) 1099511627776 := root129_rdn_cert (-708973631945 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172246401702851028926290984960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-708973630585 : Int)-1) * 172246401702851028926290984960000 < (-111065816573051332739089549264257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138557849815673978399764741357567 rfl
  have hInt84 : (-111065816573051332739089549264257 : Int) * 1099511627776 ≤ (-708973630585 : Int) * 172246401702851028926290984960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33688551887177050526526243602432 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P04AtanValue.hi))) = N3.frac (-708973630585) 1099511627776 := root129_rup_cert (-708973630585 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082P04.g.lo = N3.frac (-708973631945) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-708973631945 : Int) * 1099511627776 = (-708973631945 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P04AtanValue.lo))) = q11EdgeS001G026082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082P04.g.hi = N3.frac (-708973630585) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-708973630585 : Int) * 1099511627776 = (-708973630585 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P04AtanValue.hi))) = q11EdgeS001G026082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082P04.l.lo = N3.frac (1106368217297) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1106368217297 : Int) * 2199023255552 = (1106368217297 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.lo) = q11EdgeS001G026082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082P04.l.hi = N3.frac (17287003421) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (17287003421 : Int) * 34359738368 = (17287003421 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P04LogValue.hi) = q11EdgeS001G026082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082P04.a.lo = N3.frac (412382087047) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412382087047 : Int) * 274877906944 = (412382087047 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G026082P04AtanValue.lo = q11EdgeS001G026082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082P04.a.hi = N3.frac (824764174095) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (824764174095 : Int) * 549755813888 = (824764174095 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G026082P04AtanValue.hi = q11EdgeS001G026082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082P04_exact : edge (q11EdgeS001G026082X - pinnedEdge 4) q11EdgeS001G026082Y = q11EdgeS001G026082P04 := by
  rw [q11EdgeS001G026082P04U_exact]
  exact q11EdgeS001G026082P04AtU_exact

end Li2Lean.P0.Q11Data
end
