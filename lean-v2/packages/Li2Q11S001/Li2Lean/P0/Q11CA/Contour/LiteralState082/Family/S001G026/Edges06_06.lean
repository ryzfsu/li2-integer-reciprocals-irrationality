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
def q11EdgeS001G026082P06U : Rat := ((7017012811252054133481 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082P06LogArgument : Rat := ((49580123794636536216289393336386857765177361 : Rat) / 25130470502197057979084271764086584025000000)
def q11EdgeS001G026082P06AtanArgument : Rat := ((2339004270417351377827 : Rat) / 194837539550000000000)
theorem q11EdgeS001G026082P06U_exact : q11EdgeS001G026082X - pinnedEdge 6 = q11EdgeS001G026082P06U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 32 - (32 : Int) * 5013030071942223845000) * (5013030071942223845000 : Int) = (7017012811252054133481 : Int) * 5013030071942223845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G026082X - pinnedEdge 6) = N3.frac (7017012811252054133481) (5013030071942223845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082P06U = N3.frac (7017012811252054133481) (5013030071942223845000) := rfl
  have hInt9 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7017012811252054133481 : Int) * 5013030071942223845000 = (7017012811252054133481 : Int) * 5013030071942223845000 := rfl
  have hBridge12 : (q11EdgeS001G026082X - pinnedEdge 6) = q11EdgeS001G026082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082P06LogArgument_exact : q11EdgeS001G026082P06U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082P06LogArgument := by
  have hBridge1 : q11EdgeS001G026082P06U = N3.frac (7017012811252054133481) (5013030071942223845000) := rfl
  have hInt2 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7017012811252054133481 : Int) * (7017012811252054133481 : Int) * (25130470502197057979084271764086584025000000 : Int) = (49238468793275455888466893336386857765177361 : Int) * 5013030071942223845000 * 5013030071942223845000 := rfl
  have hBridge6 : (q11EdgeS001G026082P06U * q11EdgeS001G026082P06U) = N3.frac (49238468793275455888466893336386857765177361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06U ^ 2) = (q11EdgeS001G026082P06U * q11EdgeS001G026082P06U) := pow_two q11EdgeS001G026082P06U
  have hBridge8 : (q11EdgeS001G026082P06U ^ 2) = N3.frac (49238468793275455888466893336386857765177361) (25130470502197057979084271764086584025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49238468793275455888466893336386857765177361 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 25130470502197057979084271764086584025000000) * (25130470502197057979084271764086584025000000 : Int) = (49580123794636536216289393336386857765177361 : Int) * 25130470502197057979084271764086584025000000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082P06U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (49580123794636536216289393336386857765177361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082P06LogArgument = N3.frac (49580123794636536216289393336386857765177361) (25130470502197057979084271764086584025000000) := rfl
  have hInt23 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49580123794636536216289393336386857765177361 : Int) * 25130470502197057979084271764086584025000000 = (49580123794636536216289393336386857765177361 : Int) * 25130470502197057979084271764086584025000000 := rfl
  have hBridge26 : ((q11EdgeS001G026082P06U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082P06AtanArgument_exact : q11EdgeS001G026082P06U / q11EdgeS001G026082Y = q11EdgeS001G026082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G026082P06U = N3.frac (7017012811252054133481) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7017012811252054133481 : Int) * 1002606014388444769 * (194837539550000000000 : Int) = (2339004270417351377827 : Int) * 5013030071942223845000 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082P06U / q11EdgeS001G026082Y) = N3.frac (2339004270417351377827) (194837539550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082P06AtanArgument = N3.frac (2339004270417351377827) (194837539550000000000) := rfl
  have hInt10 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2339004270417351377827 : Int) * 194837539550000000000 = (2339004270417351377827 : Int) * 194837539550000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082P06U / q11EdgeS001G026082Y) = q11EdgeS001G026082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082P06LogK : Int := 1
def q11EdgeS001G026082P06LogDown : Rat := ((1084618026033 : Rat) / 1099511627776)
def q11EdgeS001G026082P06LogUp : Rat := ((542309013017 : Rat) / 549755813888)
def q11EdgeS001G026082P06LogY : Rat := ((-14893601743 : Rat) / 2184129653809)
theorem q11EdgeS001G026082P06LogK_exact : logRed q11EdgeS001G026082P06LogArgument = q11EdgeS001G026082P06LogK := by
  have hBridge1 : q11EdgeS001G026082P06LogArgument = N3.frac (49580123794636536216289393336386857765177361) (25130470502197057979084271764086584025000000) := rfl
  have hInt2 : (25130470502197057979084271764086584025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1557112325672457386916707314844965940303759 : Int) * 49580123794636536216289393336386857765177361 + (3072040448357120450590393564380790697476834 : Int) * 25130470502197057979084271764086584025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082P06LogArgument.num = (49580123794636536216289393336386857765177361 : Int) ∧ q11EdgeS001G026082P06LogArgument.den = (25130470502197057979084271764086584025000000 : Nat) := N3.canonical hInt2 (-1557112325672457386916707314844965940303759) (3072040448357120450590393564380790697476834) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49580123794636536216289393336386857765177361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49580123794636536216289393336386857765177361 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49580123794636536216289393336386857765177361 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (49580123794636536216289393336386857765177361 : Int) * 1 * (50260941004394115958168543528173168050000000 : Int) = (49580123794636536216289393336386857765177361 : Int) * 25130470502197057979084271764086584025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082P06LogArgument / pow2z (1 : Int)) = N3.frac (49580123794636536216289393336386857765177361) (50260941004394115958168543528173168050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50260941004394115958168543528173168050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50260941004394115958168543528173168049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49580123794636536216289393336386857765177361 : Int) * 3 ≤ (4 : Int) * 50260941004394115958168543528173168050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52303392633666855183805994103532098904467917 rfl
  have hBridge42 : (q11EdgeS001G026082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50260941004394115958168543528173168050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50260941004394115958168543528173168049999999 rfl
  have hInt45 : (2 : Int) * 50260941004394115958168543528173168050000000 ≤ (49580123794636536216289393336386857765177361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48218489375121376732531092952814237195532083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G026082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G026082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49580123794636536216289393336386857765177361 : Int) - (Nat.log2 25130470502197057979084271764086584025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G026082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G026082P06LogDown_exact : rdn (q11EdgeS001G026082P06LogArgument / pow2z q11EdgeS001G026082P06LogK) = q11EdgeS001G026082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G026082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P06LogArgument = N3.frac (49580123794636536216289393336386857765177361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50260941004394115958168543528173168050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49580123794636536216289393336386857765177361 : Int) * 1 * (50260941004394115958168543528173168050000000 : Int) = (49580123794636536216289393336386857765177361 : Int) * 25130470502197057979084271764086584025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P06LogArgument / pow2z q11EdgeS001G026082P06LogK) = N3.frac (49580123794636536216289393336386857765177361) (50260941004394115958168543528173168050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50260941004394115958168543528173168050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1084618026033 : Int) * 50260941004394115958168543528173168050000000 ≤ (49580123794636536216289393336386857765177361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29393443745856790532422658856961916803979136 rfl
  have hInt18 : (49580123794636536216289393336386857765177361 : Int) * 1099511627776 < ((1084618026033 : Int)+1) * 50260941004394115958168543528173168050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20867497258537325425745884671211251246020863 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082P06LogArgument / pow2z q11EdgeS001G026082P06LogK)) = N3.frac (1084618026033) 1099511627776 := root129_rdn_cert (1084618026033 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P06LogDown = N3.frac (1084618026033) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084618026033 : Int) * 1099511627776 = (1084618026033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082P06LogArgument / pow2z q11EdgeS001G026082P06LogK)) = q11EdgeS001G026082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P06LogUp_exact : rup (q11EdgeS001G026082P06LogArgument / pow2z q11EdgeS001G026082P06LogK) = q11EdgeS001G026082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G026082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P06LogArgument = N3.frac (49580123794636536216289393336386857765177361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50260941004394115958168543528173168050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49580123794636536216289393336386857765177361 : Int) * 1 * (50260941004394115958168543528173168050000000 : Int) = (49580123794636536216289393336386857765177361 : Int) * 25130470502197057979084271764086584025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P06LogArgument / pow2z q11EdgeS001G026082P06LogK) = N3.frac (49580123794636536216289393336386857765177361) (50260941004394115958168543528173168050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50260941004394115958168543528173168050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1084618026034 : Int)-1) * 50260941004394115958168543528173168050000000 < (49580123794636536216289393336386857765177361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29393443745856790532422658856961916803979135 rfl
  have hInt18 : (49580123794636536216289393336386857765177361 : Int) * 1099511627776 ≤ (1084618026034 : Int) * 50260941004394115958168543528173168050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20867497258537325425745884671211251246020864 rfl
  have hBridge19 : (rup (q11EdgeS001G026082P06LogArgument / pow2z q11EdgeS001G026082P06LogK)) = N3.frac (1084618026034) 1099511627776 := root129_rup_cert (1084618026034 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P06LogUp = N3.frac (542309013017) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084618026034 : Int) * 549755813888 = (542309013017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082P06LogArgument / pow2z q11EdgeS001G026082P06LogK)) = q11EdgeS001G026082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P06LogY_exact : logCoordinate q11EdgeS001G026082P06LogDown = q11EdgeS001G026082P06LogY := by
  have hBridge1 : q11EdgeS001G026082P06LogDown = N3.frac (1084618026033) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1084618026033 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-14893601743 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082P06LogDown - (1 : Rat)) = N3.frac (-14893601743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1084618026033 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2184129653809 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082P06LogDown + (1 : Rat)) = N3.frac (2184129653809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14893601743 : Int) * 1099511627776 * (2184129653809 : Int) = (-14893601743 : Int) * 1099511627776 * (2184129653809 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082P06LogDown - (1 : Rat)) / (q11EdgeS001G026082P06LogDown + (1 : Rat))) = N3.frac (-14893601743) (2184129653809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082P06LogDown = ((q11EdgeS001G026082P06LogDown - (1 : Rat)) / (q11EdgeS001G026082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082P06LogDown = N3.frac (-14893601743) (2184129653809) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt23 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14893601743 : Int) * 2184129653809 = (-14893601743 : Int) * 2184129653809 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082P06LogDown = q11EdgeS001G026082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082P06LogH0 : Rat := ((8560401281902277278306582687277473350489182197893499073038581229780824778349352626923139993392953280719993930658522086425837548 : Rat) / 8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465)
def q11EdgeS001G026082P06LogH1 : Rat := ((598165585942866496824604321615405412658478508074229057863018746713555638890227776060124551332198151267 : Rat) / 1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265)
def q11EdgeS001G026082P06LogH2 : Rat := ((75234692639350063849507251049918731947432771646267500281777132480662293377888 : Rat) / 376160969123595491985083094186578825708991839190053214455543219947086641041065)
def q11EdgeS001G026082P06LogH3 : Rat := ((2253017487636198931037484684253208016904741783776815 : Rat) / 15770552036996451077153067370643367737383049986861173)
def q11EdgeS001G026082P06LogH4 : Rat := ((52476642165481955904035732 : Rat) / 472271812120134396632639619)
def q11EdgeS001G026082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P06LogP1 : Rat := ((221819372879092638049 : Rat) / 4770422344647822188208481)
def q11EdgeS001G026082P06LogP2 : Rat := ((49203834184473938576508836727950122526401 : Rat) / 22756929346315225219557095772934152579196320327361)
def q11EdgeS001G026082P06LogP3 : Rat := ((10914363642046869600762525295956772125863217783998635739631649 : Rat) / 108560164249233908220803201785448434548049592839842197534067307344036548641)
def q11EdgeS001G026082P06LogP4 : Rat := ((2421017298453206136120108217719877116507817208337655011693020444674228618942012801 : Rat) / 517877833273183103815175698774280357945673303044809985999604017299998075556651346498973130205224321)
def q11EdgeS001G026082P06LogP5 : Rat := ((537028538872325240160201070810482532531665268299216154654626233992481421307703272963648976589017665249 : Rat) / 2470495987644192085618886168315445187515232727435194798063385962346671243104507871990007685418860548762838149819349719666401)
def q11EdgeS001G026082P06LogP6 : Rat := ((119123333710834607896957319892067405100205299974239718853931368993150228118674609060151064410344317913297984653206202459201 : Rat) / 11785309261820643963740228602122503544712895026143675753628783079610560875638959227705662976983316959403555396184077435619203756907906374811158946881)
theorem q11EdgeS001G026082P06LogH6_exact : hsum (q11EdgeS001G026082P06LogY ^ 2) 6 0 = q11EdgeS001G026082P06LogH6 := by
  have hBridge1 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt2 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge6 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge8 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082P06LogH5_exact : hsum (q11EdgeS001G026082P06LogY ^ 2) 5 1 = q11EdgeS001G026082P06LogH5 := by
  have hBridge1 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt2 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge6 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge8 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (221819372879092638049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4770422344647822188208481 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH6)) = q11EdgeS001G026082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P06LogY ^ 2) 5 0 q11EdgeS001G026082P06LogH6 q11EdgeS001G026082P06LogH5 q11EdgeS001G026082P06LogH6_exact hBridge32
theorem q11EdgeS001G026082P06LogH4_exact : hsum (q11EdgeS001G026082P06LogY ^ 2) 4 2 = q11EdgeS001G026082P06LogH4 := by
  have hBridge1 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt2 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge6 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge8 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P06LogH4 = N3.frac (52476642165481955904035732) (472271812120134396632639619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52474645791126044070293291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (221819372879092638049 : Int) * (1 : Int) * (52474645791126044070293291 : Int) = (221819372879092638049 : Int) * 4770422344647822188208481 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH5) = N3.frac (221819372879092638049) (52474645791126044070293291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52474645791126044070293291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472271812120134396632639619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52474645791126044070293291 + (221819372879092638049 : Int) * 9) * (472271812120134396632639619 : Int) = (52476642165481955904035732 : Int) * 9 * 52474645791126044070293291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH5)) = N3.frac (52476642165481955904035732) (472271812120134396632639619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472271812120134396632639619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472271812120134396632639619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52476642165481955904035732 : Int) * 472271812120134396632639619 = (52476642165481955904035732 : Int) * 472271812120134396632639619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH5)) = q11EdgeS001G026082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P06LogY ^ 2) 4 1 q11EdgeS001G026082P06LogH5 q11EdgeS001G026082P06LogH4 q11EdgeS001G026082P06LogH5_exact hBridge32
theorem q11EdgeS001G026082P06LogH3_exact : hsum (q11EdgeS001G026082P06LogY ^ 2) 3 3 = q11EdgeS001G026082P06LogH3 := by
  have hBridge1 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt2 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge6 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge8 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P06LogH3 = N3.frac (2253017487636198931037484684253208016904741783776815) (15770552036996451077153067370643367737383049986861173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P06LogH4 = N3.frac (52476642165481955904035732) (472271812120134396632639619) := rfl
  have hInt19 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472271812120134396632639619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2252936005285207296736152481520481105340435712408739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (221819372879092638049 : Int) * (52476642165481955904035732 : Int) * (2252936005285207296736152481520481105340435712408739 : Int) = (11640335855947757333171818960987366329438766868 : Int) * 4770422344647822188208481 * 472271812120134396632639619 := rfl
  have hBridge23 : ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH4) = N3.frac (11640335855947757333171818960987366329438766868) (2252936005285207296736152481520481105340435712408739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2252936005285207296736152481520481105340435712408739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15770552036996451077153067370643367737383049986861173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2252936005285207296736152481520481105340435712408739 + (11640335855947757333171818960987366329438766868 : Int) * 7) * (15770552036996451077153067370643367737383049986861173 : Int) = (2253017487636198931037484684253208016904741783776815 : Int) * 7 * 2252936005285207296736152481520481105340435712408739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH4)) = N3.frac (2253017487636198931037484684253208016904741783776815) (15770552036996451077153067370643367737383049986861173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15770552036996451077153067370643367737383049986861173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15770552036996451077153067370643367737383049986861173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2253017487636198931037484684253208016904741783776815 : Int) * 15770552036996451077153067370643367737383049986861173 = (2253017487636198931037484684253208016904741783776815 : Int) * 15770552036996451077153067370643367737383049986861173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH4)) = q11EdgeS001G026082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P06LogY ^ 2) 3 2 q11EdgeS001G026082P06LogH4 q11EdgeS001G026082P06LogH3 q11EdgeS001G026082P06LogH4_exact hBridge32
theorem q11EdgeS001G026082P06LogH2_exact : hsum (q11EdgeS001G026082P06LogY ^ 2) 2 4 = q11EdgeS001G026082P06LogH2 := by
  have hBridge1 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt2 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge6 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge8 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P06LogH2 = N3.frac (75234692639350063849507251049918731947432771646267500281777132480662293377888) (376160969123595491985083094186578825708991839190053214455543219947086641041065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P06LogH3 = N3.frac (2253017487636198931037484684253208016904741783776815) (15770552036996451077153067370643367737383049986861173) := rfl
  have hInt19 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15770552036996451077153067370643367737383049986861173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75232193824719098397016618837315765141798367838010642891108643989417328208213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (221819372879092638049 : Int) * (2253017487636198931037484684253208016904741783776815 : Int) * (75232193824719098397016618837315765141798367838010642891108643989417328208213 : Int) = (499762926193090498126442520593361126880761651371478133697698248993033935 : Int) * 4770422344647822188208481 * 15770552036996451077153067370643367737383049986861173 := rfl
  have hBridge23 : ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH3) = N3.frac (499762926193090498126442520593361126880761651371478133697698248993033935) (75232193824719098397016618837315765141798367838010642891108643989417328208213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75232193824719098397016618837315765141798367838010642891108643989417328208213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (376160969123595491985083094186578825708991839190053214455543219947086641041065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75232193824719098397016618837315765141798367838010642891108643989417328208213 + (499762926193090498126442520593361126880761651371478133697698248993033935 : Int) * 5) * (376160969123595491985083094186578825708991839190053214455543219947086641041065 : Int) = (75234692639350063849507251049918731947432771646267500281777132480662293377888 : Int) * 5 * 75232193824719098397016618837315765141798367838010642891108643989417328208213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH3)) = N3.frac (75234692639350063849507251049918731947432771646267500281777132480662293377888) (376160969123595491985083094186578825708991839190053214455543219947086641041065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (376160969123595491985083094186578825708991839190053214455543219947086641041065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (376160969123595491985083094186578825708991839190053214455543219947086641041065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75234692639350063849507251049918731947432771646267500281777132480662293377888 : Int) * 376160969123595491985083094186578825708991839190053214455543219947086641041065 = (75234692639350063849507251049918731947432771646267500281777132480662293377888 : Int) * 376160969123595491985083094186578825708991839190053214455543219947086641041065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH3)) = q11EdgeS001G026082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P06LogY ^ 2) 2 3 q11EdgeS001G026082P06LogH3 q11EdgeS001G026082P06LogH2 q11EdgeS001G026082P06LogH3_exact hBridge32
theorem q11EdgeS001G026082P06LogH1_exact : hsum (q11EdgeS001G026082P06LogY ^ 2) 1 5 = q11EdgeS001G026082P06LogH1 := by
  have hBridge1 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt2 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge6 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge8 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P06LogH1 = N3.frac (598165585942866496824604321615405412658478508074229057863018746713555638890227776060124551332198151267) (1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P06LogH2 = N3.frac (75234692639350063849507251049918731947432771646267500281777132480662293377888) (376160969123595491985083094186578825708991839190053214455543219947086641041065) := rfl
  have hInt19 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (376160969123595491985083094186578825708991839190053214455543219947086641041065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (221819372879092638049 : Int) * (75234692639350063849507251049918731947432771646267500281777132480662293377888 : Int) * (1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 : Int) = (16688512340011918076389531111599231225843057473524033476106732057861622295470853810585945164060512 : Int) * 4770422344647822188208481 * 376160969123595491985083094186578825708991839190053214455543219947086641041065 := rfl
  have hBridge23 : ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH2) = N3.frac (16688512340011918076389531111599231225843057473524033476106732057861622295470853810585945164060512) (1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 + (16688512340011918076389531111599231225843057473524033476106732057861622295470853810585945164060512 : Int) * 3) * (1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 : Int) = (598165585942866496824604321615405412658478508074229057863018746713555638890227776060124551332198151267 : Int) * 3 * 1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH2)) = N3.frac (598165585942866496824604321615405412658478508074229057863018746713555638890227776060124551332198151267) (1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (598165585942866496824604321615405412658478508074229057863018746713555638890227776060124551332198151267 : Int) * 1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 = (598165585942866496824604321615405412658478508074229057863018746713555638890227776060124551332198151267 : Int) * 1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH2)) = q11EdgeS001G026082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P06LogY ^ 2) 1 4 q11EdgeS001G026082P06LogH2 q11EdgeS001G026082P06LogH1 q11EdgeS001G026082P06LogH2_exact hBridge32
theorem q11EdgeS001G026082P06LogH0_exact : hsum (q11EdgeS001G026082P06LogY ^ 2) 0 6 = q11EdgeS001G026082P06LogH0 := by
  have hBridge1 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt2 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge6 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge8 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P06LogH0 = N3.frac (8560401281902277278306582687277473350489182197893499073038581229780824778349352626923139993392953280719993930658522086425837548) (8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P06LogH1 = N3.frac (598165585942866496824604321615405412658478508074229057863018746713555638890227776060124551332198151267) (1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265) := rfl
  have hInt19 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (221819372879092638049 : Int) * (598165585942866496824604321615405412658478508074229057863018746713555638890227776060124551332198151267 : Int) * (8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 : Int) = (132684715151701637142114064455775748900797330549097748948870249608920992232850477763363416601479256759741534475307781758083 : Int) * 4770422344647822188208481 * 1794446692291579454719583796252881440281757995050266601488627919944493331803796915618941896161102272265 := rfl
  have hBridge23 : ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH1) = N3.frac (132684715151701637142114064455775748900797330549097748948870249608920992232850477763363416601479256759741534475307781758083) (8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 + (132684715151701637142114064455775748900797330549097748948870249608920992232850477763363416601479256759741534475307781758083 : Int) * 1) * (8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 : Int) = (8560401281902277278306582687277473350489182197893499073038581229780824778349352626923139993392953280719993930658522086425837548 : Int) * 1 * 8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH1)) = N3.frac (8560401281902277278306582687277473350489182197893499073038581229780824778349352626923139993392953280719993930658522086425837548) (8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8560401281902277278306582687277473350489182197893499073038581229780824778349352626923139993392953280719993930658522086425837548 : Int) * 8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 = (8560401281902277278306582687277473350489182197893499073038581229780824778349352626923139993392953280719993930658522086425837548 : Int) * 8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P06LogY ^ 2) * q11EdgeS001G026082P06LogH1)) = q11EdgeS001G026082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P06LogY ^ 2) 0 5 q11EdgeS001G026082P06LogH1 q11EdgeS001G026082P06LogH0 q11EdgeS001G026082P06LogH1_exact hBridge32
theorem q11EdgeS001G026082P06LogP0_exact : (q11EdgeS001G026082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P06LogP0 := by
  have hBridge1 : q11EdgeS001G026082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082P06LogP1_exact : (q11EdgeS001G026082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P06LogP1 := by
  have hBridge1 : q11EdgeS001G026082P06LogP1 = N3.frac (221819372879092638049) (4770422344647822188208481) := rfl
  have hBridge2 : q11EdgeS001G026082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt4 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge8 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge10 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (221819372879092638049 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 1 * 4770422344647822188208481 := rfl
  have hBridge15 : (q11EdgeS001G026082P06LogP0 * (q11EdgeS001G026082P06LogY ^ 2)) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (221819372879092638049 : Int) * 4770422344647822188208481 = (221819372879092638049 : Int) * 4770422344647822188208481 := rfl
  have hBridge19 : (q11EdgeS001G026082P06LogP0 * (q11EdgeS001G026082P06LogY ^ 2)) = q11EdgeS001G026082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P06LogY ^ 2) 0 q11EdgeS001G026082P06LogP0 q11EdgeS001G026082P06LogP1 q11EdgeS001G026082P06LogP0_exact hBridge19
theorem q11EdgeS001G026082P06LogP2_exact : (q11EdgeS001G026082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P06LogP2 := by
  have hBridge1 : q11EdgeS001G026082P06LogP2 = N3.frac (49203834184473938576508836727950122526401) (22756929346315225219557095772934152579196320327361) := rfl
  have hBridge2 : q11EdgeS001G026082P06LogP1 = N3.frac (221819372879092638049) (4770422344647822188208481) := rfl
  have hBridge3 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt4 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge8 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge10 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge9.trans hBridge8
  have hInt11 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22756929346315225219557095772934152579196320327361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (221819372879092638049 : Int) * (221819372879092638049 : Int) * (22756929346315225219557095772934152579196320327361 : Int) = (49203834184473938576508836727950122526401 : Int) * 4770422344647822188208481 * 4770422344647822188208481 := rfl
  have hBridge15 : (q11EdgeS001G026082P06LogP1 * (q11EdgeS001G026082P06LogY ^ 2)) = N3.frac (49203834184473938576508836727950122526401) (22756929346315225219557095772934152579196320327361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22756929346315225219557095772934152579196320327361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22756929346315225219557095772934152579196320327361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49203834184473938576508836727950122526401 : Int) * 22756929346315225219557095772934152579196320327361 = (49203834184473938576508836727950122526401 : Int) * 22756929346315225219557095772934152579196320327361 := rfl
  have hBridge19 : (q11EdgeS001G026082P06LogP1 * (q11EdgeS001G026082P06LogY ^ 2)) = q11EdgeS001G026082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P06LogY ^ 2) 1 q11EdgeS001G026082P06LogP1 q11EdgeS001G026082P06LogP2 q11EdgeS001G026082P06LogP1_exact hBridge19
theorem q11EdgeS001G026082P06LogP3_exact : (q11EdgeS001G026082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P06LogP3 := by
  have hBridge1 : q11EdgeS001G026082P06LogP3 = N3.frac (10914363642046869600762525295956772125863217783998635739631649) (108560164249233908220803201785448434548049592839842197534067307344036548641) := rfl
  have hBridge2 : q11EdgeS001G026082P06LogP2 = N3.frac (49203834184473938576508836727950122526401) (22756929346315225219557095772934152579196320327361) := rfl
  have hBridge3 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt4 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge8 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge10 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge9.trans hBridge8
  have hInt11 : (22756929346315225219557095772934152579196320327361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108560164249233908220803201785448434548049592839842197534067307344036548641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49203834184473938576508836727950122526401 : Int) * (221819372879092638049 : Int) * (108560164249233908220803201785448434548049592839842197534067307344036548641 : Int) = (10914363642046869600762525295956772125863217783998635739631649 : Int) * 22756929346315225219557095772934152579196320327361 * 4770422344647822188208481 := rfl
  have hBridge15 : (q11EdgeS001G026082P06LogP2 * (q11EdgeS001G026082P06LogY ^ 2)) = N3.frac (10914363642046869600762525295956772125863217783998635739631649) (108560164249233908220803201785448434548049592839842197534067307344036548641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108560164249233908220803201785448434548049592839842197534067307344036548641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108560164249233908220803201785448434548049592839842197534067307344036548641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10914363642046869600762525295956772125863217783998635739631649 : Int) * 108560164249233908220803201785448434548049592839842197534067307344036548641 = (10914363642046869600762525295956772125863217783998635739631649 : Int) * 108560164249233908220803201785448434548049592839842197534067307344036548641 := rfl
  have hBridge19 : (q11EdgeS001G026082P06LogP2 * (q11EdgeS001G026082P06LogY ^ 2)) = q11EdgeS001G026082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P06LogY ^ 2) 2 q11EdgeS001G026082P06LogP2 q11EdgeS001G026082P06LogP3 q11EdgeS001G026082P06LogP2_exact hBridge19
theorem q11EdgeS001G026082P06LogP4_exact : (q11EdgeS001G026082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P06LogP4 := by
  have hBridge1 : q11EdgeS001G026082P06LogP4 = N3.frac (2421017298453206136120108217719877116507817208337655011693020444674228618942012801) (517877833273183103815175698774280357945673303044809985999604017299998075556651346498973130205224321) := rfl
  have hBridge2 : q11EdgeS001G026082P06LogP3 = N3.frac (10914363642046869600762525295956772125863217783998635739631649) (108560164249233908220803201785448434548049592839842197534067307344036548641) := rfl
  have hBridge3 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt4 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge8 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge10 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge9.trans hBridge8
  have hInt11 : (108560164249233908220803201785448434548049592839842197534067307344036548641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (517877833273183103815175698774280357945673303044809985999604017299998075556651346498973130205224321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10914363642046869600762525295956772125863217783998635739631649 : Int) * (221819372879092638049 : Int) * (517877833273183103815175698774280357945673303044809985999604017299998075556651346498973130205224321 : Int) = (2421017298453206136120108217719877116507817208337655011693020444674228618942012801 : Int) * 108560164249233908220803201785448434548049592839842197534067307344036548641 * 4770422344647822188208481 := rfl
  have hBridge15 : (q11EdgeS001G026082P06LogP3 * (q11EdgeS001G026082P06LogY ^ 2)) = N3.frac (2421017298453206136120108217719877116507817208337655011693020444674228618942012801) (517877833273183103815175698774280357945673303044809985999604017299998075556651346498973130205224321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517877833273183103815175698774280357945673303044809985999604017299998075556651346498973130205224321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517877833273183103815175698774280357945673303044809985999604017299998075556651346498973130205224321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2421017298453206136120108217719877116507817208337655011693020444674228618942012801 : Int) * 517877833273183103815175698774280357945673303044809985999604017299998075556651346498973130205224321 = (2421017298453206136120108217719877116507817208337655011693020444674228618942012801 : Int) * 517877833273183103815175698774280357945673303044809985999604017299998075556651346498973130205224321 := rfl
  have hBridge19 : (q11EdgeS001G026082P06LogP3 * (q11EdgeS001G026082P06LogY ^ 2)) = q11EdgeS001G026082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P06LogY ^ 2) 3 q11EdgeS001G026082P06LogP3 q11EdgeS001G026082P06LogP4 q11EdgeS001G026082P06LogP3_exact hBridge19
theorem q11EdgeS001G026082P06LogP5_exact : (q11EdgeS001G026082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P06LogP5 := by
  have hBridge1 : q11EdgeS001G026082P06LogP5 = N3.frac (537028538872325240160201070810482532531665268299216154654626233992481421307703272963648976589017665249) (2470495987644192085618886168315445187515232727435194798063385962346671243104507871990007685418860548762838149819349719666401) := rfl
  have hBridge2 : q11EdgeS001G026082P06LogP4 = N3.frac (2421017298453206136120108217719877116507817208337655011693020444674228618942012801) (517877833273183103815175698774280357945673303044809985999604017299998075556651346498973130205224321) := rfl
  have hBridge3 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt4 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge8 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge10 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge9.trans hBridge8
  have hInt11 : (517877833273183103815175698774280357945673303044809985999604017299998075556651346498973130205224321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2470495987644192085618886168315445187515232727435194798063385962346671243104507871990007685418860548762838149819349719666401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2421017298453206136120108217719877116507817208337655011693020444674228618942012801 : Int) * (221819372879092638049 : Int) * (2470495987644192085618886168315445187515232727435194798063385962346671243104507871990007685418860548762838149819349719666401 : Int) = (537028538872325240160201070810482532531665268299216154654626233992481421307703272963648976589017665249 : Int) * 517877833273183103815175698774280357945673303044809985999604017299998075556651346498973130205224321 * 4770422344647822188208481 := rfl
  have hBridge15 : (q11EdgeS001G026082P06LogP4 * (q11EdgeS001G026082P06LogY ^ 2)) = N3.frac (537028538872325240160201070810482532531665268299216154654626233992481421307703272963648976589017665249) (2470495987644192085618886168315445187515232727435194798063385962346671243104507871990007685418860548762838149819349719666401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2470495987644192085618886168315445187515232727435194798063385962346671243104507871990007685418860548762838149819349719666401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2470495987644192085618886168315445187515232727435194798063385962346671243104507871990007685418860548762838149819349719666401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (537028538872325240160201070810482532531665268299216154654626233992481421307703272963648976589017665249 : Int) * 2470495987644192085618886168315445187515232727435194798063385962346671243104507871990007685418860548762838149819349719666401 = (537028538872325240160201070810482532531665268299216154654626233992481421307703272963648976589017665249 : Int) * 2470495987644192085618886168315445187515232727435194798063385962346671243104507871990007685418860548762838149819349719666401 := rfl
  have hBridge19 : (q11EdgeS001G026082P06LogP4 * (q11EdgeS001G026082P06LogY ^ 2)) = q11EdgeS001G026082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P06LogY ^ 2) 4 q11EdgeS001G026082P06LogP4 q11EdgeS001G026082P06LogP5 q11EdgeS001G026082P06LogP4_exact hBridge19
theorem q11EdgeS001G026082P06LogP6_exact : (q11EdgeS001G026082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P06LogP6 := by
  have hBridge1 : q11EdgeS001G026082P06LogP6 = N3.frac (119123333710834607896957319892067405100205299974239718853931368993150228118674609060151064410344317913297984653206202459201) (11785309261820643963740228602122503544712895026143675753628783079610560875638959227705662976983316959403555396184077435619203756907906374811158946881) := rfl
  have hBridge2 : q11EdgeS001G026082P06LogP5 = N3.frac (537028538872325240160201070810482532531665268299216154654626233992481421307703272963648976589017665249) (2470495987644192085618886168315445187515232727435194798063385962346671243104507871990007685418860548762838149819349719666401) := rfl
  have hBridge3 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hInt4 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge8 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge10 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge9.trans hBridge8
  have hInt11 : (2470495987644192085618886168315445187515232727435194798063385962346671243104507871990007685418860548762838149819349719666401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11785309261820643963740228602122503544712895026143675753628783079610560875638959227705662976983316959403555396184077435619203756907906374811158946881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (537028538872325240160201070810482532531665268299216154654626233992481421307703272963648976589017665249 : Int) * (221819372879092638049 : Int) * (11785309261820643963740228602122503544712895026143675753628783079610560875638959227705662976983316959403555396184077435619203756907906374811158946881 : Int) = (119123333710834607896957319892067405100205299974239718853931368993150228118674609060151064410344317913297984653206202459201 : Int) * 2470495987644192085618886168315445187515232727435194798063385962346671243104507871990007685418860548762838149819349719666401 * 4770422344647822188208481 := rfl
  have hBridge15 : (q11EdgeS001G026082P06LogP5 * (q11EdgeS001G026082P06LogY ^ 2)) = N3.frac (119123333710834607896957319892067405100205299974239718853931368993150228118674609060151064410344317913297984653206202459201) (11785309261820643963740228602122503544712895026143675753628783079610560875638959227705662976983316959403555396184077435619203756907906374811158946881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11785309261820643963740228602122503544712895026143675753628783079610560875638959227705662976983316959403555396184077435619203756907906374811158946881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11785309261820643963740228602122503544712895026143675753628783079610560875638959227705662976983316959403555396184077435619203756907906374811158946881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119123333710834607896957319892067405100205299974239718853931368993150228118674609060151064410344317913297984653206202459201 : Int) * 11785309261820643963740228602122503544712895026143675753628783079610560875638959227705662976983316959403555396184077435619203756907906374811158946881 = (119123333710834607896957319892067405100205299974239718853931368993150228118674609060151064410344317913297984653206202459201 : Int) * 11785309261820643963740228602122503544712895026143675753628783079610560875638959227705662976983316959403555396184077435619203756907906374811158946881 := rfl
  have hBridge19 : (q11EdgeS001G026082P06LogP5 * (q11EdgeS001G026082P06LogY ^ 2)) = q11EdgeS001G026082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P06LogY ^ 2) 5 q11EdgeS001G026082P06LogP5 q11EdgeS001G026082P06LogP6 q11EdgeS001G026082P06LogP5_exact hBridge19
def q11EdgeS001G026082P06LogPositive : QI := ⟨((747127990999 : Rat) / 1099511627776), ((747127991001 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082P06LogPositive_exact : logPos q11EdgeS001G026082P06LogArgument q11EdgeS001G026082P06LogK = q11EdgeS001G026082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082P06LogArgument q11EdgeS001G026082P06LogK q11EdgeS001G026082P06LogDown q11EdgeS001G026082P06LogUp q11EdgeS001G026082P06LogY q11EdgeS001G026082P06LogH0 q11EdgeS001G026082P06LogP6 q11EdgeS001G026082P06LogPositive
    q11EdgeS001G026082P06LogDown_exact q11EdgeS001G026082P06LogUp_exact q11EdgeS001G026082P06LogY_exact q11EdgeS001G026082P06LogH0_exact q11EdgeS001G026082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P06LogDown = N3.frac (1084618026033) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082P06LogUp = N3.frac (542309013017) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G026082P06LogY = N3.frac (-14893601743) (2184129653809) := rfl
  have hBridge7 : q11EdgeS001G026082P06LogH0 = N3.frac (8560401281902277278306582687277473350489182197893499073038581229780824778349352626923139993392953280719993930658522086425837548) (8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465) := rfl
  have hBridge8 : q11EdgeS001G026082P06LogP6 = N3.frac (119123333710834607896957319892067405100205299974239718853931368993150228118674609060151064410344317913297984653206202459201) (11785309261820643963740228602122503544712895026143675753628783079610560875638959227705662976983316959403555396184077435619203756907906374811158946881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1084618026033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1084618026032 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2184129653809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2184129653808 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14893601743 : Int) * 1 < (0 : Int) * 2184129653809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14893601742 rfl
  have hBridge16 : q11EdgeS001G026082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G026082P06LogY) = N3.frac (14893601743) (2184129653809) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14893601743) (2184129653809))
  have hInt18 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14893601743 : Int) * (8560401281902277278306582687277473350489182197893499073038581229780824778349352626923139993392953280719993930658522086425837548 : Int) * (18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185 : Int) = (-127495207452919191227856215999609401017481733885191188722576297710110775426801506947264106532630297465648869900605185684195850745127646164 : Int) * 2184129653809 * 8560268597187125576669440573213017574740281400562949975289632359531215857357119776445376629976351801463234189124046778644079465 := rfl
  have hBridge22 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogH0) = N3.frac (-127495207452919191227856215999609401017481733885191188722576297710110775426801506947264106532630297465648869900605185684195850745127646164) (18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-127495207452919191227856215999609401017481733885191188722576297710110775426801506947264106532630297465648869900605185684195850745127646164 : Int) * (18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185 : Int) = (-254990414905838382455712431999218802034963467770382377445152595420221550853603013894528213065260594931297739801210371368391701490255292328 : Int) * 1 * 18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogH0)) = N3.frac (-254990414905838382455712431999218802034963467770382377445152595420221550853603013894528213065260594931297739801210371368391701490255292328) (18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11785309261820643963740228602122503544712895026143675753628783079610560875638959227705662976983316959403555396184077435619203756907906374811158946881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25740643438052324441573391045560343669722150765749344528067981163167771211849639919681835679267400405710605954591282889097019987127497742711280788401271550319729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14893601743 : Int) * (119123333710834607896957319892067405100205299974239718853931368993150228118674609060151064410344317913297984653206202459201 : Int) * (25740643438052324441573391045560343669722150765749344528067981163167771211849639919681835679267400405710605954591282889097019987127497742711280788401271550319729 : Int) = (1774175490587656974158845103941103676473904745354174531822742199638758392569139768348109484745209400503640987109379147484766899987343 : Int) * 2184129653809 * 11785309261820643963740228602122503544712895026143675753628783079610560875638959227705662976983316959403555396184077435619203756907906374811158946881 := rfl
  have hBridge32 : ((-q11EdgeS001G026082P06LogY) * q11EdgeS001G026082P06LogP6) = N3.frac (1774175490587656974158845103941103676473904745354174531822742199638758392569139768348109484745209400503640987109379147484766899987343) (25740643438052324441573391045560343669722150765749344528067981163167771211849639919681835679267400405710605954591282889097019987127497742711280788401271550319729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2184129653809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14893601743 : Int) * (-14893601743 : Int) * (4770422344647822188208481 : Int) = (221819372879092638049 : Int) * 2184129653809 * 2184129653809 := rfl
  have hBridge37 : (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) = N3.frac (221819372879092638049) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G026082P06LogY ^ 2) = (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogY) := pow_two q11EdgeS001G026082P06LogY
  have hBridge39 : (q11EdgeS001G026082P06LogY ^ 2) = N3.frac (221819372879092638049) (4770422344647822188208481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4770422344647822188208481 - (221819372879092638049 : Int) * 1) * (4770422344647822188208481 : Int) = (4770200525274943095570432 : Int) * 1 * 4770422344647822188208481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G026082P06LogY ^ 2)) = N3.frac (4770200525274943095570432) (4770422344647822188208481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25740643438052324441573391045560343669722150765749344528067981163167771211849639919681835679267400405710605954591282889097019987127497742711280788401271550319729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4770422344647822188208481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25739446526547971125592451960535315662705346381078414748308473440253321637329658472137391647956541502478610061574775925005344034665522131366645030443107313778688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4770200525274943095570432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1774175490587656974158845103941103676473904745354174531822742199638758392569139768348109484745209400503640987109379147484766899987343 : Int) * 4770422344647822188208481 * (25739446526547971125592451960535315662705346381078414748308473440253321637329658472137391647956541502478610061574775925005344034665522131366645030443107313778688 : Int) = (1774175490587656974158845103941103676473904745354174531822742199638758392569139768348109484745209400503640987109379147484766899987343 : Int) * 25740643438052324441573391045560343669722150765749344528067981163167771211849639919681835679267400405710605954591282889097019987127497742711280788401271550319729 * (4770200525274943095570432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G026082P06LogY) * q11EdgeS001G026082P06LogP6) / ((1 : Rat) - (q11EdgeS001G026082P06LogY ^ 2))) = N3.frac (1774175490587656974158845103941103676473904745354174531822742199638758392569139768348109484745209400503640987109379147484766899987343) (25739446526547971125592451960535315662705346381078414748308473440253321637329658472137391647956541502478610061574775925005344034665522131366645030443107313778688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25739446526547971125592451960535315662705346381078414748308473440253321637329658472137391647956541502478610061574775925005344034665522131366645030443107313778688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12869723263273985562796225980267657831352673190539207374154236720126660818664829236068695823978270751239305030787387962502672017332761065683322515221553656889344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1774175490587656974158845103941103676473904745354174531822742199638758392569139768348109484745209400503640987109379147484766899987343 : Int) * (12869723263273985562796225980267657831352673190539207374154236720126660818664829236068695823978270751239305030787387962502672017332761065683322515221553656889344 : Int) = (1774175490587656974158845103941103676473904745354174531822742199638758392569139768348109484745209400503640987109379147484766899987343 : Int) * 1 * 25739446526547971125592451960535315662705346381078414748308473440253321637329658472137391647956541502478610061574775925005344034665522131366645030443107313778688 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G026082P06LogY) * q11EdgeS001G026082P06LogP6) / ((1 : Rat) - (q11EdgeS001G026082P06LogY ^ 2)))) = N3.frac (1774175490587656974158845103941103676473904745354174531822742199638758392569139768348109484745209400503640987109379147484766899987343) (12869723263273985562796225980267657831352673190539207374154236720126660818664829236068695823978270751239305030787387962502672017332761065683322515221553656889344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G026082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G026082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G026082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G026082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((542309013017 : Int) * 1099511627776 - (1084618026033 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G026082P06LogUp - q11EdgeS001G026082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084618026033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1084618026033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1084618026033 : Int) = (1 : Int) * 1099511627776 * (1084618026033 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G026082P06LogUp - q11EdgeS001G026082P06LogDown) / q11EdgeS001G026082P06LogDown) = N3.frac (1) (1084618026033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12869723263273985562796225980267657831352673190539207374154236720126660818664829236068695823978270751239305030787387962502672017332761065683322515221553656889344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-254990414905838382455712431999218802034963467770382377445152595420221550853603013894528213065260594931297739801210371368391701490255292328 : Int) * 12869723263273985562796225980267657831352673190539207374154236720126660818664829236068695823978270751239305030787387962502672017332761065683322515221553656889344 - (1774175490587656974158845103941103676473904745354174531822742199638758392569139768348109484745209400503640987109379147484766899987343 : Int) * 18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185) * (14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320 : Int) = (-202725901853984321928398379244078492582389307043126450062432251396372755077585437440166924054304279099015519095106813842757950817516692109252146957785666497588781 : Int) * 18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185 * 12869723263273985562796225980267657831352673190539207374154236720126660818664829236068695823978270751239305030787387962502672017332761065683322515221553656889344 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P06LogY) * q11EdgeS001G026082P06LogP6) / ((1 : Rat) - (q11EdgeS001G026082P06LogY ^ 2))))) = N3.frac (-202725901853984321928398379244078492582389307043126450062432251396372755077585437440166924054304279099015519095106813842757950817516692109252146957785666497588781) (14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G026082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1417592083843369801047290898056902389069780114657667590822996464895848583751476074949201934499254485862865191513007459324892633439954665266441107280816504832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-202725901853984321928398379244078492582389307043126450062432251396372755077585437440166924054304279099015519095106813842757950817516692109252146957785666497588781 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320) * (1417592083843369801047290898056902389069780114657667590822996464895848583751476074949201934499254485862865191513007459324892633439954665266441107280816504832000000000000000000000 : Int) = (963266507513285474536059216830736703577888113650117175487388459468978251328589751022751366948268479436326110776669757214842090521276594150567998811757315877192810728145291774819 : Int) * 14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P06LogY) * q11EdgeS001G026082P06LogP6) / ((1 : Rat) - (q11EdgeS001G026082P06LogY ^ 2))))) + ((q11EdgeS001G026082P06LogK : Rat) * L2.lo)) = N3.frac (963266507513285474536059216830736703577888113650117175487388459468978251328589751022751366948268479436326110776669757214842090521276594150567998811757315877192810728145291774819) (1417592083843369801047290898056902389069780114657667590822996464895848583751476074949201934499254485862865191513007459324892633439954665266441107280816504832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12869723263273985562796225980267657831352673190539207374154236720126660818664829236068695823978270751239305030787387962502672017332761065683322515221553656889344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-254990414905838382455712431999218802034963467770382377445152595420221550853603013894528213065260594931297739801210371368391701490255292328 : Int) * 12869723263273985562796225980267657831352673190539207374154236720126660818664829236068695823978270751239305030787387962502672017332761065683322515221553656889344 + (1774175490587656974158845103941103676473904745354174531822742199638758392569139768348109484745209400503640987109379147484766899987343 : Int) * 18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185) * (14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320 : Int) = (-202725901853984321928398375145733109324901696736194259958482758741652793309442268929632442888772392264302654210973904081324235654106011886586316267974127526826451 : Int) * 18696736487686370656962834726401446594329723598498797587241129829929798312058257143008987931428868351986687189132997123597014936317935932185 * 12869723263273985562796225980267657831352673190539207374154236720126660818664829236068695823978270751239305030787387962502672017332761065683322515221553656889344 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P06LogY) * q11EdgeS001G026082P06LogP6) / ((1 : Rat) - (q11EdgeS001G026082P06LogY ^ 2))))) = N3.frac (-202725901853984321928398375145733109324901696736194259958482758741652793309442268929632442888772392264302654210973904081324235654106011886586316267974127526826451) (14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1084618026033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-202725901853984321928398375145733109324901696736194259958482758741652793309442268929632442888772392264302654210973904081324235654106011886586316267974127526826451 : Int) * 1084618026033 + (1 : Int) * 14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320) * (14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320 : Int) = (-202725901840279469148615058891595183379327753971012522674852376604901969290559960539033408541938131238246858136806908778120670557092892051329303790199987994579411 : Int) * 14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320 * 1084618026033 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P06LogY) * q11EdgeS001G026082P06LogP6) / ((1 : Rat) - (q11EdgeS001G026082P06LogY ^ 2))))) + ((q11EdgeS001G026082P06LogUp - q11EdgeS001G026082P06LogDown) / q11EdgeS001G026082P06LogDown)) = N3.frac (-202725901840279469148615058891595183379327753971012522674852376604901969290559960539033408541938131238246858136806908778120670557092892051329303790199987994579411) (14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G026082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1417592083843369801047290898056902389069780114657667590822996464895848583751476074949201934499254485862865191513007459324892633439954665266441107280816504832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-202725901840279469148615058891595183379327753971012522674852376604901969290559960539033408541938131238246858136806908778120670557092892051329303790199987994579411 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320) * (1417592083843369801047290898056902389069780114657667590822996464895848583751476074949201934499254485862865191513007459324892633439954665266441107280816504832000000000000000000000 : Int) = (963266507514592471148097624225295110648819662157743048307555258282468505759758652496071356034221622139232529065376995200674178760086488059508641106412640577917756512244955935901 : Int) * 14864530369081453325029641007209144795212337535072784517148143411746293245557877767659343676694902717681397310559433096690586180019339030864237505080894473707192320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P06LogY) * q11EdgeS001G026082P06LogP6) / ((1 : Rat) - (q11EdgeS001G026082P06LogY ^ 2))))) + ((q11EdgeS001G026082P06LogUp - q11EdgeS001G026082P06LogDown) / q11EdgeS001G026082P06LogDown)) + ((q11EdgeS001G026082P06LogK : Rat) * L2.hi)) = N3.frac (963266507514592471148097624225295110648819662157743048307555258282468505759758652496071356034221622139232529065376995200674178760086488059508641106412640577917756512244955935901) (1417592083843369801047290898056902389069780114657667590822996464895848583751476074949201934499254485862865191513007459324892633439954665266441107280816504832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1417592083843369801047290898056902389069780114657667590822996464895848583751476074949201934499254485862865191513007459324892633439954665266441107280816504832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747127990999 : Int) * 1417592083843369801047290898056902389069780114657667590822996464895848583751476074949201934499254485862865191513007459324892633439954665266441107280816504832000000000000000000000 ≤ (963266507513285474536059216830736703577888113650117175487388459468978251328589751022751366948268479436326110776669757214842090521276594150567998811757315877192810728145291774819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52200010230293049099054089443889552979360790536213403058897540300037215924723982627368323746187452146812097773505042479712837866670871224653199715740629939705576761702737772544 rfl
  have hInt115 : (963266507513285474536059216830736703577888113650117175487388459468978251328589751022751366948268479436326110776669757214842090521276594150567998811757315877192810728145291774819 : Int) * 1099511627776 < ((747127990999 : Int)+1) * 1417592083843369801047290898056902389069780114657667590822996464895848583751476074949201934499254485862865191513007459324892633439954665266441107280816504832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1365392073613076751948236808613012836090419324121454187764098924595811367826752092321833610753067033716053093739502416845179795573283794041787907565075874892294423238297262227455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P06LogY) * q11EdgeS001G026082P06LogP6) / ((1 : Rat) - (q11EdgeS001G026082P06LogY ^ 2))))) + ((q11EdgeS001G026082P06LogK : Rat) * L2.lo))) = N3.frac (747127990999) 1099511627776 := root129_rdn_cert (747127990999 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1417592083843369801047290898056902389069780114657667590822996464895848583751476074949201934499254485862865191513007459324892633439954665266441107280816504832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747127991001 : Int)-1) * 1417592083843369801047290898056902389069780114657667590822996464895848583751476074949201934499254485862865191513007459324892633439954665266441107280816504832000000000000000000000 < (963266507514592471148097624225295110648819662157743048307555258282468505759758652496071356034221622139232529065376995200674178760086488059508641106412640577917756512244955935901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71665898786989719873312434652562356201607649592898495487676152931104441493073742493060698982385305098378462775756548421951673259909335117639978994829311432475977127902027186175 rfl
  have hInt119 : (963266507514592471148097624225295110648819662157743048307555258282468505759758652496071356034221622139232529065376995200674178760086488059508641106412640577917756512244955935901 : Int) * 1099511627776 ≤ (747127991001 : Int) * 1417592083843369801047290898056902389069780114657667590822996464895848583751476074949201934499254485862865191513007459324892633439954665266441107280816504832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1345926185056380081173978463404340032868172465064769095335320311964744142258402332456141235516869180764486728737250910902940960180045330148801128285987193399524022872097972813824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P06LogY) * q11EdgeS001G026082P06LogP6) / ((1 : Rat) - (q11EdgeS001G026082P06LogY ^ 2))))) + ((q11EdgeS001G026082P06LogUp - q11EdgeS001G026082P06LogDown) / q11EdgeS001G026082P06LogDown)) + ((q11EdgeS001G026082P06LogK : Rat) * L2.hi))) = N3.frac (747127991001) 1099511627776 := root129_rup_cert (747127991001 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G026082P06LogPositive.lo = N3.frac (747127990999) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G026082P06LogPositive.hi = N3.frac (747127991001) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747127990999 : Int) * 1099511627776 = (747127990999 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P06LogY) * q11EdgeS001G026082P06LogP6) / ((1 : Rat) - (q11EdgeS001G026082P06LogY ^ 2))))) + ((q11EdgeS001G026082P06LogK : Rat) * L2.lo))) = q11EdgeS001G026082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747127991001 : Int) * 1099511627776 = (747127991001 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G026082P06LogY * q11EdgeS001G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P06LogY) * q11EdgeS001G026082P06LogP6) / ((1 : Rat) - (q11EdgeS001G026082P06LogY ^ 2))))) + ((q11EdgeS001G026082P06LogUp - q11EdgeS001G026082P06LogDown) / q11EdgeS001G026082P06LogDown)) + ((q11EdgeS001G026082P06LogK : Rat) * L2.hi))) = q11EdgeS001G026082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G026082P06LogValue : QI := ⟨((747127990999 : Rat) / 1099511627776), ((747127991001 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082P06LogValue_exact : logI q11EdgeS001G026082P06LogArgument = q11EdgeS001G026082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082P06LogArgument q11EdgeS001G026082P06LogK q11EdgeS001G026082P06LogPositive q11EdgeS001G026082P06LogValue q11EdgeS001G026082P06LogK_exact q11EdgeS001G026082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P06LogArgument = N3.frac (49580123794636536216289393336386857765177361) (25130470502197057979084271764086584025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt7 : (0 : Int) * 25130470502197057979084271764086584025000000 < (49580123794636536216289393336386857765177361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49580123794636536216289393336386857765177360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P06LogPositive.lo = N3.frac (747127990999) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G026082P06LogPositive.hi = N3.frac (747127991001) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G026082P06LogValue.lo = N3.frac (747127990999) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G026082P06LogValue.hi = N3.frac (747127991001) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747127990999 : Int) * 1099511627776 = (747127990999 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G026082P06LogPositive.lo = q11EdgeS001G026082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (747127991001 : Int) * 1099511627776 = (747127991001 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G026082P06LogPositive.hi = q11EdgeS001G026082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082P06AtanMagnitude : Rat := ((2339004270417351377827 : Rat) / 194837539550000000000)
def q11EdgeS001G026082P06AtanReduced : Rat := ((194837539550000000000 : Rat) / 2339004270417351377827)
def q11EdgeS001G026082P06AtanRatio : Rat := ((194837539550000000000 : Rat) / 2339004270417351377827)
def q11EdgeS001G026082P06AtanDown : Rat := ((45794302937 : Rat) / 549755813888)
def q11EdgeS001G026082P06AtanUp : Rat := ((91588605875 : Rat) / 1099511627776)
def q11EdgeS001G026082P06AtanIndex : Nat := 0
theorem q11EdgeS001G026082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082P06AtanArgument = q11EdgeS001G026082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082P06AtanArgument = N3.frac (2339004270417351377827) (194837539550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt5 : (0 : Int) * 194837539550000000000 ≤ (2339004270417351377827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2339004270417351377827 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082P06AtanMagnitude = N3.frac (2339004270417351377827) (194837539550000000000) := rfl
  have hInt8 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2339004270417351377827 : Int) * 194837539550000000000 = (2339004270417351377827 : Int) * 194837539550000000000 := rfl
  have hBridge11 : q11EdgeS001G026082P06AtanArgument = q11EdgeS001G026082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082P06AtanMagnitude = q11EdgeS001G026082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G026082P06AtanMagnitude = N3.frac (2339004270417351377827) (194837539550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt5 : (1 : Int) * 194837539550000000000 < (2339004270417351377827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144166730867351377826 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2339004270417351377827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2339004270417351377827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 194837539550000000000 * (2339004270417351377827 : Int) = (194837539550000000000 : Int) * 1 * (2339004270417351377827 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082P06AtanMagnitude) = N3.frac (194837539550000000000) (2339004270417351377827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082P06AtanReduced = N3.frac (194837539550000000000) (2339004270417351377827) := rfl
  have hInt14 : (2339004270417351377827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2339004270417351377827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (194837539550000000000 : Int) * 2339004270417351377827 = (194837539550000000000 : Int) * 2339004270417351377827 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082P06AtanMagnitude) = q11EdgeS001G026082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082P06AtanIndex_exact : atIdx q11EdgeS001G026082P06AtanReduced = q11EdgeS001G026082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G026082P06AtanReduced = N3.frac (194837539550000000000) (2339004270417351377827) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2339004270417351377827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2339004270417351377826 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (194837539550000000000 : Int) * 8 < (1 : Int) * 2339004270417351377827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 780303954017351377826 rfl
  have hBridge13 : q11EdgeS001G026082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082P06AtanIndex]
theorem q11EdgeS001G026082P06AtanRatio_exact : (q11EdgeS001G026082P06AtanReduced - (q11EdgeS001G026082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082P06AtanReduced * ((q11EdgeS001G026082P06AtanIndex : Rat) / 4)) = q11EdgeS001G026082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G026082P06AtanReduced = N3.frac (194837539550000000000) (2339004270417351377827) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2339004270417351377827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2339004270417351377827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((194837539550000000000 : Int) * 1 - (0 : Int) * 2339004270417351377827) * (2339004270417351377827 : Int) = (194837539550000000000 : Int) * 2339004270417351377827 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082P06AtanReduced - ((q11EdgeS001G026082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (194837539550000000000) (2339004270417351377827) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2339004270417351377827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194837539550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2339004270417351377827 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082P06AtanReduced * ((q11EdgeS001G026082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082P06AtanReduced * ((q11EdgeS001G026082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2339004270417351377827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2339004270417351377827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (194837539550000000000 : Int) * 1 * (2339004270417351377827 : Int) = (194837539550000000000 : Int) * 2339004270417351377827 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P06AtanReduced - ((q11EdgeS001G026082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P06AtanReduced * ((q11EdgeS001G026082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (194837539550000000000) (2339004270417351377827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082P06AtanRatio = N3.frac (194837539550000000000) (2339004270417351377827) := rfl
  have hInt35 : (2339004270417351377827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2339004270417351377827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (194837539550000000000 : Int) * 2339004270417351377827 = (194837539550000000000 : Int) * 2339004270417351377827 := rfl
  have hBridge38 : ((q11EdgeS001G026082P06AtanReduced - ((q11EdgeS001G026082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P06AtanReduced * ((q11EdgeS001G026082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082P06AtanDown_exact : rdn q11EdgeS001G026082P06AtanRatio = q11EdgeS001G026082P06AtanDown := by
  have hBridge1 : q11EdgeS001G026082P06AtanRatio = N3.frac (194837539550000000000) (2339004270417351377827) := rfl
  have hInt2 : 0 < (2339004270417351377827 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91588605874 : Int) * 2339004270417351377827 ≤ (194837539550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1633565706032034444202 rfl
  have hInt4 : (194837539550000000000 : Int) * 1099511627776 < ((91588605874 : Int)+1) * 2339004270417351377827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 705438564385316933624 rfl
  have hBridge5 : (rdn q11EdgeS001G026082P06AtanRatio) = N3.frac (91588605874) 1099511627776 := root129_rdn_cert (91588605874 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91588605874 : Int) * 549755813888 = (45794302937 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082P06AtanRatio) = q11EdgeS001G026082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082P06AtanUp_exact : rup q11EdgeS001G026082P06AtanRatio = q11EdgeS001G026082P06AtanUp := by
  have hBridge1 : q11EdgeS001G026082P06AtanRatio = N3.frac (194837539550000000000) (2339004270417351377827) := rfl
  have hInt2 : 0 < (2339004270417351377827 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91588605875 : Int)-1) * 2339004270417351377827 < (194837539550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1633565706032034444201 rfl
  have hInt4 : (194837539550000000000 : Int) * 1099511627776 ≤ (91588605875 : Int) * 2339004270417351377827 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 705438564385316933625 rfl
  have hBridge5 : (rup q11EdgeS001G026082P06AtanRatio) = N3.frac (91588605875) 1099511627776 := root129_rup_cert (91588605875 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P06AtanUp = N3.frac (91588605875) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91588605875 : Int) * 1099511627776 = (91588605875 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082P06AtanRatio) = q11EdgeS001G026082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082P06AtanH0 : Rat := ((8717662747677522262062207120583461733044233634291673035584887757978063132981225938140320735176271145938835175716591321397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G026082P06AtanH1 : Rat := ((9597049232894855051676540595794344903729573353203503109658887471102275617706467016388604962274427 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G026082P06AtanH2 : Rat := ((19037328071875384303790540392359408372994033803911933780363627017090292437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G026082P06AtanH3 : Rat := ((8994514687888648811080460277308043018733254736735 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G026082P06AtanH4 : Rat := ((3305671940306858689008263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G026082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P06AtanP1 : Rat := ((2097118181485726825969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G026082P06AtanP2 : Rat := ((4397904667118001876713956234243919212788961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G026082P06AtanP3 : Rat := ((9222925837854094882922436729628872983219016574966780138771328209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G026082P06AtanP4 : Rat := ((19341565461058302897644057936138170771146164657780813221367271047033334435459923459521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G026082P06AtanP5 : Rat := ((40561548586781731708325823502619138601506950702346302166886201296410866493751189432904323755997817183100849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G026082P06AtanP6 : Rat := ((85062361010556658095639141630418123020584436666944006317239173529314819661738605383849514197876300478252180561275572889999147681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G026082P06AtanH6_exact : hsum (-q11EdgeS001G026082P06AtanDown ^ 2) 6 0 = q11EdgeS001G026082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge8 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (-2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082P06AtanH5_exact : hsum (-q11EdgeS001G026082P06AtanDown ^ 2) 5 1 = q11EdgeS001G026082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge8 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (-2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2097118181485726825969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH6)) = q11EdgeS001G026082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P06AtanDown ^ 2) 5 0 q11EdgeS001G026082P06AtanH6 q11EdgeS001G026082P06AtanH5 q11EdgeS001G026082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c2aaa2d34d0d7fe7 : q11EdgeS001G026082P06AtanH4 = N3.frac (3305671940306858689008263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanH4_exact : hsum (-q11EdgeS001G026082P06AtanDown ^ 2) 4 2 = q11EdgeS001G026082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge8 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (-2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P06AtanH4 = N3.frac (3305671940306858689008263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c2aaa2d34d0d7fe7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2097118181485726825969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2097118181485726825969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH5) = N3.frac (-2097118181485726825969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2097118181485726825969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3305671940306858689008263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH5)) = N3.frac (3305671940306858689008263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3305671940306858689008263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3305671940306858689008263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH5)) = q11EdgeS001G026082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P06AtanDown ^ 2) 4 1 q11EdgeS001G026082P06AtanH5 q11EdgeS001G026082P06AtanH4 q11EdgeS001G026082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a93f69140cbed322 : q11EdgeS001G026082P06AtanH3 = N3.frac (8994514687888648811080460277308043018733254736735) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanH3_exact : hsum (-q11EdgeS001G026082P06AtanDown ^ 2) 3 3 = q11EdgeS001G026082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge8 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (-2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P06AtanH3 = N3.frac (8994514687888648811080460277308043018733254736735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a93f69140cbed322
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P06AtanH4 = N3.frac (3305671940306858689008263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c2aaa2d34d0d7fe7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2097118181485726825969 : Int) * (3305671940306858689008263 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6932384728044713614977089303422595055403981847 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH4) = N3.frac (-6932384728044713614977089303422595055403981847) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6932384728044713614977089303422595055403981847 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8994514687888648811080460277308043018733254736735 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH4)) = N3.frac (8994514687888648811080460277308043018733254736735) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8994514687888648811080460277308043018733254736735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8994514687888648811080460277308043018733254736735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH4)) = q11EdgeS001G026082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P06AtanDown ^ 2) 3 2 q11EdgeS001G026082P06AtanH4 q11EdgeS001G026082P06AtanH3 q11EdgeS001G026082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5f5f4f0f8b8eabbc : q11EdgeS001G026082P06AtanH2 = N3.frac (19037328071875384303790540392359408372994033803911933780363627017090292437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanH2_exact : hsum (-q11EdgeS001G026082P06AtanDown ^ 2) 2 4 = q11EdgeS001G026082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge8 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (-2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P06AtanH2 = N3.frac (19037328071875384303790540392359408372994033803911933780363627017090292437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f5f4f0f8b8eabbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P06AtanH3 = N3.frac (8994514687888648811080460277308043018733254736735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a93f69140cbed322
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2097118181485726825969 : Int) * (8994514687888648811080460277308043018733254736735 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-18862560285611702995720571574501236240088053388875550109378026256271215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH3) = N3.frac (-18862560285611702995720571574501236240088053388875550109378026256271215) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-18862560285611702995720571574501236240088053388875550109378026256271215 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19037328071875384303790540392359408372994033803911933780363627017090292437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH3)) = N3.frac (19037328071875384303790540392359408372994033803911933780363627017090292437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19037328071875384303790540392359408372994033803911933780363627017090292437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19037328071875384303790540392359408372994033803911933780363627017090292437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH3)) = q11EdgeS001G026082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P06AtanDown ^ 2) 2 3 q11EdgeS001G026082P06AtanH3 q11EdgeS001G026082P06AtanH2 q11EdgeS001G026082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_54a489c0a5c746f4 : q11EdgeS001G026082P06AtanH1 = N3.frac (9597049232894855051676540595794344903729573353203503109658887471102275617706467016388604962274427) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanH1_exact : hsum (-q11EdgeS001G026082P06AtanDown ^ 2) 1 5 = q11EdgeS001G026082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge8 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (-2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P06AtanH1 = N3.frac (9597049232894855051676540595794344903729573353203503109658887471102275617706467016388604962274427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_54a489c0a5c746f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P06AtanH2 = N3.frac (19037328071875384303790540392359408372994033803911933780363627017090292437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5f5f4f0f8b8eabbc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2097118181485726825969 : Int) * (19037328071875384303790540392359408372994033803911933780363627017090292437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-39923526826438484129123742587814050825597441022801379750616657939379785717907340160306015896453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH2) = N3.frac (-39923526826438484129123742587814050825597441022801379750616657939379785717907340160306015896453) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-39923526826438484129123742587814050825597441022801379750616657939379785717907340160306015896453 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9597049232894855051676540595794344903729573353203503109658887471102275617706467016388604962274427 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH2)) = N3.frac (9597049232894855051676540595794344903729573353203503109658887471102275617706467016388604962274427) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9597049232894855051676540595794344903729573353203503109658887471102275617706467016388604962274427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9597049232894855051676540595794344903729573353203503109658887471102275617706467016388604962274427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH2)) = q11EdgeS001G026082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P06AtanDown ^ 2) 1 4 q11EdgeS001G026082P06AtanH2 q11EdgeS001G026082P06AtanH1 q11EdgeS001G026082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_465e1fb53d992511 : q11EdgeS001G026082P06AtanH0 = N3.frac (8717662747677522262062207120583461733044233634291673035584887757978063132981225938140320735176271145938835175716591321397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanH0_exact : hsum (-q11EdgeS001G026082P06AtanDown ^ 2) 0 6 = q11EdgeS001G026082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge8 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (-2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P06AtanH0 = N3.frac (8717662747677522262062207120583461733044233634291673035584887757978063132981225938140320735176271145938835175716591321397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_465e1fb53d992511
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P06AtanH1 = N3.frac (9597049232894855051676540595794344903729573353203503109658887471102275617706467016388604962274427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_54a489c0a5c746f4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2097118181485726825969 : Int) * (9597049232894855051676540595794344903729573353203503109658887471102275617706467016388604962274427 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-20126146434917448052792812024386064370249346326744417499325787347468127065995487046906949507007746566442647413848194763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH1) = N3.frac (-20126146434917448052792812024386064370249346326744417499325787347468127065995487046906949507007746566442647413848194763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-20126146434917448052792812024386064370249346326744417499325787347468127065995487046906949507007746566442647413848194763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8717662747677522262062207120583461733044233634291673035584887757978063132981225938140320735176271145938835175716591321397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH1)) = N3.frac (8717662747677522262062207120583461733044233634291673035584887757978063132981225938140320735176271145938835175716591321397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8717662747677522262062207120583461733044233634291673035584887757978063132981225938140320735176271145938835175716591321397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8717662747677522262062207120583461733044233634291673035584887757978063132981225938140320735176271145938835175716591321397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P06AtanDown ^ 2)) * q11EdgeS001G026082P06AtanH1)) = q11EdgeS001G026082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P06AtanDown ^ 2) 0 5 q11EdgeS001G026082P06AtanH1 q11EdgeS001G026082P06AtanH0 q11EdgeS001G026082P06AtanH1_exact hBridge33
theorem q11EdgeS001G026082P06AtanP0_exact : (q11EdgeS001G026082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G026082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3348a5769e18e3a2 : q11EdgeS001G026082P06AtanP1 = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanP1_exact : (q11EdgeS001G026082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G026082P06AtanP1 = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3348a5769e18e3a2
  have hBridge2 : q11EdgeS001G026082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge10 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2097118181485726825969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P06AtanP0 * (q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2097118181485726825969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2097118181485726825969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P06AtanP0 * (q11EdgeS001G026082P06AtanDown ^ 2)) = q11EdgeS001G026082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P06AtanDown ^ 2) 0 q11EdgeS001G026082P06AtanP0 q11EdgeS001G026082P06AtanP1 q11EdgeS001G026082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_79c46575027184d4 : q11EdgeS001G026082P06AtanP2 = N3.frac (4397904667118001876713956234243919212788961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanP2_exact : (q11EdgeS001G026082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G026082P06AtanP2 = N3.frac (4397904667118001876713956234243919212788961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_79c46575027184d4
  have hBridge2 : q11EdgeS001G026082P06AtanP1 = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3348a5769e18e3a2
  have hBridge3 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge10 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2097118181485726825969 : Int) * (2097118181485726825969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4397904667118001876713956234243919212788961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P06AtanP1 * (q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (4397904667118001876713956234243919212788961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4397904667118001876713956234243919212788961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4397904667118001876713956234243919212788961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P06AtanP1 * (q11EdgeS001G026082P06AtanDown ^ 2)) = q11EdgeS001G026082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P06AtanDown ^ 2) 1 q11EdgeS001G026082P06AtanP1 q11EdgeS001G026082P06AtanP2 q11EdgeS001G026082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_19bf00f8ea46d82c : q11EdgeS001G026082P06AtanP3 = N3.frac (9222925837854094882922436729628872983219016574966780138771328209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanP3_exact : (q11EdgeS001G026082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G026082P06AtanP3 = N3.frac (9222925837854094882922436729628872983219016574966780138771328209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_19bf00f8ea46d82c
  have hBridge2 : q11EdgeS001G026082P06AtanP2 = N3.frac (4397904667118001876713956234243919212788961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_79c46575027184d4
  have hBridge3 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge10 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4397904667118001876713956234243919212788961 : Int) * (2097118181485726825969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9222925837854094882922436729628872983219016574966780138771328209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P06AtanP2 * (q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (9222925837854094882922436729628872983219016574966780138771328209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9222925837854094882922436729628872983219016574966780138771328209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9222925837854094882922436729628872983219016574966780138771328209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P06AtanP2 * (q11EdgeS001G026082P06AtanDown ^ 2)) = q11EdgeS001G026082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P06AtanDown ^ 2) 2 q11EdgeS001G026082P06AtanP2 q11EdgeS001G026082P06AtanP3 q11EdgeS001G026082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b1c14b65d3ef4610 : q11EdgeS001G026082P06AtanP4 = N3.frac (19341565461058302897644057936138170771146164657780813221367271047033334435459923459521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanP4_exact : (q11EdgeS001G026082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G026082P06AtanP4 = N3.frac (19341565461058302897644057936138170771146164657780813221367271047033334435459923459521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b1c14b65d3ef4610
  have hBridge2 : q11EdgeS001G026082P06AtanP3 = N3.frac (9222925837854094882922436729628872983219016574966780138771328209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_19bf00f8ea46d82c
  have hBridge3 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge10 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9222925837854094882922436729628872983219016574966780138771328209 : Int) * (2097118181485726825969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (19341565461058302897644057936138170771146164657780813221367271047033334435459923459521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P06AtanP3 * (q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (19341565461058302897644057936138170771146164657780813221367271047033334435459923459521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19341565461058302897644057936138170771146164657780813221367271047033334435459923459521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (19341565461058302897644057936138170771146164657780813221367271047033334435459923459521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P06AtanP3 * (q11EdgeS001G026082P06AtanDown ^ 2)) = q11EdgeS001G026082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P06AtanDown ^ 2) 3 q11EdgeS001G026082P06AtanP3 q11EdgeS001G026082P06AtanP4 q11EdgeS001G026082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_806a1ef10ca723b1 : q11EdgeS001G026082P06AtanP5 = N3.frac (40561548586781731708325823502619138601506950702346302166886201296410866493751189432904323755997817183100849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanP5_exact : (q11EdgeS001G026082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G026082P06AtanP5 = N3.frac (40561548586781731708325823502619138601506950702346302166886201296410866493751189432904323755997817183100849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_806a1ef10ca723b1
  have hBridge2 : q11EdgeS001G026082P06AtanP4 = N3.frac (19341565461058302897644057936138170771146164657780813221367271047033334435459923459521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b1c14b65d3ef4610
  have hBridge3 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge10 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19341565461058302897644057936138170771146164657780813221367271047033334435459923459521 : Int) * (2097118181485726825969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (40561548586781731708325823502619138601506950702346302166886201296410866493751189432904323755997817183100849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P06AtanP4 * (q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (40561548586781731708325823502619138601506950702346302166886201296410866493751189432904323755997817183100849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40561548586781731708325823502619138601506950702346302166886201296410866493751189432904323755997817183100849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (40561548586781731708325823502619138601506950702346302166886201296410866493751189432904323755997817183100849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P06AtanP4 * (q11EdgeS001G026082P06AtanDown ^ 2)) = q11EdgeS001G026082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P06AtanDown ^ 2) 4 q11EdgeS001G026082P06AtanP4 q11EdgeS001G026082P06AtanP5 q11EdgeS001G026082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5de836277f71ab13 : q11EdgeS001G026082P06AtanP6 = N3.frac (85062361010556658095639141630418123020584436666944006317239173529314819661738605383849514197876300478252180561275572889999147681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanP6_exact : (q11EdgeS001G026082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G026082P06AtanP6 = N3.frac (85062361010556658095639141630418123020584436666944006317239173529314819661738605383849514197876300478252180561275572889999147681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5de836277f71ab13
  have hBridge2 : q11EdgeS001G026082P06AtanP5 = N3.frac (40561548586781731708325823502619138601506950702346302166886201296410866493751189432904323755997817183100849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_806a1ef10ca723b1
  have hBridge3 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45794302937 : Int) * (45794302937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2097118181485726825969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P06AtanDown ^ 2) = (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanDown) := pow_two q11EdgeS001G026082P06AtanDown
  have hBridge10 : (q11EdgeS001G026082P06AtanDown ^ 2) = N3.frac (2097118181485726825969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40561548586781731708325823502619138601506950702346302166886201296410866493751189432904323755997817183100849 : Int) * (2097118181485726825969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (85062361010556658095639141630418123020584436666944006317239173529314819661738605383849514197876300478252180561275572889999147681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P06AtanP5 * (q11EdgeS001G026082P06AtanDown ^ 2)) = N3.frac (85062361010556658095639141630418123020584436666944006317239173529314819661738605383849514197876300478252180561275572889999147681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85062361010556658095639141630418123020584436666944006317239173529314819661738605383849514197876300478252180561275572889999147681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (85062361010556658095639141630418123020584436666944006317239173529314819661738605383849514197876300478252180561275572889999147681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P06AtanP5 * (q11EdgeS001G026082P06AtanDown ^ 2)) = q11EdgeS001G026082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P06AtanDown ^ 2) 5 q11EdgeS001G026082P06AtanP5 q11EdgeS001G026082P06AtanP6 q11EdgeS001G026082P06AtanP5_exact hBridge19
def q11EdgeS001G026082P06AtanSeries : QI := ⟨((1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103 : Rat) / (45045 * 2 ^ 507)), ((1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G026082P06AtanShifted : QI := ⟨((1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103 : Rat) / (45045 * 2 ^ 507)), ((1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G026082P06AtanPositive : QI := ⟨((535545754781646287602022614105284305910729666856559637051566641562049272413795124556999229796045491409822546821327713534429658872946052285623904574449770458806241936819971 : Rat) / (859165191650390625 * 2 ^ 507)), ((535545754781974206994508567120307961874393520349571685533942657566841596424268802292905199424948118773514903252251206969511975373819500134403639587259278683088617223993597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G026082P06AtanValue : QI := ⟨((1635731180503 : Rat) / 1099511627776), ((1635731180505 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_661ed61f2f0a7ff1 : q11EdgeS001G026082P06AtanSeries.lo = N3.frac (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_956abf7b4552f378 : q11EdgeS001G026082P06AtanSeries.hi = N3.frac (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanSeries_exact : atser q11EdgeS001G026082P06AtanRatio = q11EdgeS001G026082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082P06AtanRatio q11EdgeS001G026082P06AtanDown q11EdgeS001G026082P06AtanUp q11EdgeS001G026082P06AtanH0 q11EdgeS001G026082P06AtanP6 q11EdgeS001G026082P06AtanSeries
    q11EdgeS001G026082P06AtanDown_exact q11EdgeS001G026082P06AtanUp_exact q11EdgeS001G026082P06AtanH0_exact q11EdgeS001G026082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P06AtanDown = N3.frac (45794302937) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G026082P06AtanUp = N3.frac (91588605875) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082P06AtanH0 = N3.frac (8717662747677522262062207120583461733044233634291673035584887757978063132981225938140320735176271145938835175716591321397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_465e1fb53d992511
  have hBridge7 : q11EdgeS001G026082P06AtanP6 = N3.frac (85062361010556658095639141630418123020584436666944006317239173529314819661738605383849514197876300478252180561275572889999147681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5de836277f71ab13
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (45794302937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45794302937 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (45794302937 : Int) * (8717662747677522262062207120583461733044233634291673035584887757978063132981225938140320735176271145938835175716591321397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (399219288769744247654438215218837534795174658269757346408128730967990161712253576544839870161004712951175155309677209029079348042989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanH0) = N3.frac (399219288769744247654438215218837534795174658269757346408128730967990161712253576544839870161004712951175155309677209029079348042989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45794302937 : Int) * (85062361010556658095639141630418123020584436666944006317239173529314819661738605383849514197876300478252180561275572889999147681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3895371528653889055834032370458015619579577179513524399308092438084954301633181563055903820397829866153918336903876276062845546575515039097 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanP6) = N3.frac (3895371528653889055834032370458015619579577179513524399308092438084954301633181563055903820397829866153918336903876276062845546575515039097) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3895371528653889055834032370458015619579577179513524399308092438084954301633181563055903820397829866153918336903876276062845546575515039097 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3895371528653889055834032370458015619579577179513524399308092438084954301633181563055903820397829866153918336903876276062845546575515039097 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanP6) / (13 : Rat)) = N3.frac (3895371528653889055834032370458015619579577179513524399308092438084954301633181563055903820397829866153918336903876276062845546575515039097) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((399219288769744247654438215218837534795174658269757346408128730967990161712253576544839870161004712951175155309677209029079348042989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3895371528653889055834032370458015619579577179513524399308092438084954301633181563055903820397829866153918336903876276062845546575515039097 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanH0) - ((q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanP6) / (13 : Rat))) = N3.frac (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((399219288769744247654438215218837534795174658269757346408128730967990161712253576544839870161004712951175155309677209029079348042989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3895371528653889055834032370458015619579577179513524399308092438084954301633181563055903820397829866153918336903876276062845546575515039097 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1568536144116293761710770574438581177936034519309389184483665732041578778031365772610627633383158939571382351444241353301690167211518992769219579704858821313 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanH0) + ((q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanP6) / (13 : Rat))) = N3.frac (1568536144116293761710770574438581177936034519309389184483665732041578778031365772610627633383158939571382351444241353301690167211518992769219579704858821313) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((91588605875 : Int) * 549755813888 - (45794302937 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G026082P06AtanUp - q11EdgeS001G026082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1568536144116293761710770574438581177936034519309389184483665732041578778031365772610627633383158939571382351444241353301690167211518992769219579704858821313 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanH0) + ((q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P06AtanUp - q11EdgeS001G026082P06AtanDown)) = N3.frac (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082P06AtanSeries.lo = N3.frac (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_661ed61f2f0a7ff1
  have hBridge52 : q11EdgeS001G026082P06AtanSeries.hi = N3.frac (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_956abf7b4552f378
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanH0) - ((q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanP6) / (13 : Rat))) = q11EdgeS001G026082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanH0) + ((q11EdgeS001G026082P06AtanDown * q11EdgeS001G026082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P06AtanUp - q11EdgeS001G026082P06AtanDown)) = q11EdgeS001G026082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3e7e32010be43f6a : q11EdgeS001G026082P06AtanShifted.lo = N3.frac (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68353600897d5df7 : q11EdgeS001G026082P06AtanShifted.hi = N3.frac (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanShifted_exact : atanS q11EdgeS001G026082P06AtanReduced = q11EdgeS001G026082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082P06AtanReduced q11EdgeS001G026082P06AtanRatio q11EdgeS001G026082P06AtanIndex q11EdgeS001G026082P06AtanSeries q11EdgeS001G026082P06AtanShifted
    q11EdgeS001G026082P06AtanIndex_exact q11EdgeS001G026082P06AtanRatio_exact q11EdgeS001G026082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P06AtanSeries.lo = N3.frac (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_661ed61f2f0a7ff1
  have hBridge5 : q11EdgeS001G026082P06AtanSeries.hi = N3.frac (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_956abf7b4552f378
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082P06AtanSeries.lo) = N3.frac (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082P06AtanSeries.hi) = N3.frac (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082P06AtanShifted.lo = N3.frac (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e7e32010be43f6a
  have hBridge17 : q11EdgeS001G026082P06AtanShifted.hi = N3.frac (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68353600897d5df7
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082P06AtanSeries.lo) = q11EdgeS001G026082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082P06AtanSeries.hi) = q11EdgeS001G026082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_85da4f8adbd3eefc : q11EdgeS001G026082P06AtanPositive.lo = N3.frac (535545754781646287602022614105284305910729666856559637051566641562049272413795124556999229796045491409822546821327713534429658872946052285623904574449770458806241936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4629f586a7f4f82 : q11EdgeS001G026082P06AtanPositive.hi = N3.frac (535545754781974206994508567120307961874393520349571685533942657566841596424268802292905199424948118773514903252251206969511975373819500134403639587259278683088617223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P06AtanPositive_exact : atanP q11EdgeS001G026082P06AtanMagnitude = q11EdgeS001G026082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082P06AtanMagnitude q11EdgeS001G026082P06AtanReduced q11EdgeS001G026082P06AtanShifted q11EdgeS001G026082P06AtanPositive
    q11EdgeS001G026082P06AtanReduced_exact q11EdgeS001G026082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P06AtanMagnitude = N3.frac (2339004270417351377827) (194837539550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt7 : (1 : Int) * 194837539550000000000 < (2339004270417351377827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144166730867351377826 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082P06AtanShifted.lo = N3.frac (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e7e32010be43f6a
  have hBridge24 : q11EdgeS001G026082P06AtanShifted.hi = N3.frac (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68353600897d5df7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1568536144133459186936476613264580207137210444143672095047184241012581063828036288965014393924945949875641994491225533491187696670543096048574259979715003073 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (535545754781646287602022614105284305910729666856559637051566641562049272413795124556999229796045491409822546821327713534429658872946052285623904574449770458806241936819971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P06AtanShifted.hi) = N3.frac (535545754781646287602022614105284305910729666856559637051566641562049272413795124556999229796045491409822546821327713534429658872946052285623904574449770458806241936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1568536144116266766786077002987424248091707245261145498013811703317491572950769843877317315434926962157906994483268906647615423348925877249581811385637879103 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (535545754781974206994508567120307961874393520349571685533942657566841596424268802292905199424948118773514903252251206969511975373819500134403639587259278683088617223993597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P06AtanShifted.lo) = N3.frac (535545754781974206994508567120307961874393520349571685533942657566841596424268802292905199424948118773514903252251206969511975373819500134403639587259278683088617223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082P06AtanPositive.lo = N3.frac (535545754781646287602022614105284305910729666856559637051566641562049272413795124556999229796045491409822546821327713534429658872946052285623904574449770458806241936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85da4f8adbd3eefc
  have hBridge46 : q11EdgeS001G026082P06AtanPositive.hi = N3.frac (535545754781974206994508567120307961874393520349571685533942657566841596424268802292905199424948118773514903252251206969511975373819500134403639587259278683088617223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b4629f586a7f4f82
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (535545754781646287602022614105284305910729666856559637051566641562049272413795124556999229796045491409822546821327713534429658872946052285623904574449770458806241936819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (535545754781646287602022614105284305910729666856559637051566641562049272413795124556999229796045491409822546821327713534429658872946052285623904574449770458806241936819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P06AtanShifted.hi) = q11EdgeS001G026082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (535545754781974206994508567120307961874393520349571685533942657566841596424268802292905199424948118773514903252251206969511975373819500134403639587259278683088617223993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (535545754781974206994508567120307961874393520349571685533942657566841596424268802292905199424948118773514903252251206969511975373819500134403639587259278683088617223993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P06AtanShifted.lo) = q11EdgeS001G026082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082P06AtanValue_exact : atanI q11EdgeS001G026082P06AtanArgument = q11EdgeS001G026082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082P06AtanArgument q11EdgeS001G026082P06AtanMagnitude q11EdgeS001G026082P06AtanPositive q11EdgeS001G026082P06AtanValue
    q11EdgeS001G026082P06AtanMagnitude_exact q11EdgeS001G026082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P06AtanArgument = N3.frac (2339004270417351377827) (194837539550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt7 : (0 : Int) * 194837539550000000000 ≤ (2339004270417351377827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2339004270417351377827 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P06AtanPositive.lo = N3.frac (535545754781646287602022614105284305910729666856559637051566641562049272413795124556999229796045491409822546821327713534429658872946052285623904574449770458806241936819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85da4f8adbd3eefc
  have hBridge10 : q11EdgeS001G026082P06AtanPositive.hi = N3.frac (535545754781974206994508567120307961874393520349571685533942657566841596424268802292905199424948118773514903252251206969511975373819500134403639587259278683088617223993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b4629f586a7f4f82
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1635731180503 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (535545754781646287602022614105284305910729666856559637051566641562049272413795124556999229796045491409822546821327713534429658872946052285623904574449770458806241936819971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 332666459580352153920003642870120917684332886673848183378209149713291206412310789819124507999739837490215212912796513559416291593035329222232509527583825742201263275114496 rfl
  have hInt13 : (535545754781646287602022614105284305910729666856559637051566641562049272413795124556999229796045491409822546821327713534429658872946052285623904574449770458806241936819971 : Int) * 1099511627776 < ((1635731180503 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27318598849046553440211518002924013496327857867191497877344706917300460724038246618172614336247351862474461614854715441096870812016935255519403375891374257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G026082P06AtanPositive.lo) = N3.frac (1635731180503) 1099511627776 := root129_rdn_cert (1635731180503 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1635731180505 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (535545754781974206994508567120307961874393520349571685533942657566841596424268802292905199424948118773514903252251206969511975373819500134403639587259278683088617223993597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 333232586162500669323103433751729449498133010170292307653691682668621419483184662132173854920295029191397508112952884987092299177235003960603195314882367210190240871350271 rfl
  have hInt17 : (535545754781974206994508567120307961874393520349571685533942657566841596424268802292905199424948118773514903252251206969511975373819500134403639587259278683088617223993597 : Int) * 1099511627776 ≤ (1635731180505 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26752472266898038037111727121315481682527734370747373601862173961970247653164374305123267415692160161292166414698344013420863227817260517148717588592832789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G026082P06AtanPositive.hi) = N3.frac (1635731180505) 1099511627776 := root129_rup_cert (1635731180505 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082P06AtanValue.lo = N3.frac (1635731180503) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G026082P06AtanValue.hi = N3.frac (1635731180505) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635731180503 : Int) * 1099511627776 = (1635731180503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082P06AtanPositive.lo) = q11EdgeS001G026082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635731180505 : Int) * 1099511627776 = (1635731180505 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082P06AtanPositive.hi) = q11EdgeS001G026082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082P06 : EV := ⟨⟨((-825424595679 : Rat) / 1099511627776), ((-825424595677 : Rat) / 1099511627776)⟩, ⟨((747127990999 : Rat) / 2199023255552), ((747127991001 : Rat) / 2199023255552)⟩, ⟨((1635731180503 : Rat) / 1099511627776), ((1635731180505 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G026082P06AtU_exact : edge q11EdgeS001G026082P06U q11EdgeS001G026082Y = q11EdgeS001G026082P06 := by
  refine q11Edge082_exact q11EdgeS001G026082P06U q11EdgeS001G026082Y q11EdgeS001G026082P06LogArgument q11EdgeS001G026082P06AtanArgument q11EdgeS001G026082P06LogValue q11EdgeS001G026082P06AtanValue q11EdgeS001G026082P06
    q11EdgeS001G026082P06LogArgument_exact q11EdgeS001G026082P06AtanArgument_exact q11EdgeS001G026082P06LogValue_exact q11EdgeS001G026082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P06U = N3.frac (7017012811252054133481) (5013030071942223845000) := rfl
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
  have hInt18 : (0 : Int) * 5013030071942223845000 ≤ (7017012811252054133481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7017012811252054133481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082P06LogValue.lo = N3.frac (747127990999) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G026082P06LogValue.hi = N3.frac (747127991001) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747127990999 : Int) * (2199023255552 : Int) = (747127990999 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.lo) = N3.frac (747127990999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (747127991001 : Int) * (2199023255552 : Int) = (747127991001 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.hi) = N3.frac (747127991001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082P06AtanValue.lo = N3.frac (1635731180503) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G026082P06AtanValue.hi = N3.frac (1635731180505) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747127990999 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451895264553 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1451895264553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7017012811252054133481 : Int) * (-1451895264553 : Int) * (11023769708982465851282623037440000 : Int) = (-10187967671964591391295073669798993 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10187967671964591391295073669798993) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (1635731180503 : Int) * (8612320085142551446314549248 : Int) = (1493914868317600553407734375 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082P06AtanValue.lo) = N3.frac (1493914868317600553407734375) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10187967671964591391295073669798993 : Int) * 8612320085142551446314549248 + (1493914868317600553407734375 : Int) * 11023769708982465851282623037440000) * (11023769708982465851282623037440000 : Int) = (-8275756640518062682933173669798993 : Int) * 11023769708982465851282623037440000 * 8612320085142551446314549248 := rfl
  have hBridge57 : ((q11EdgeS001G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P06AtanValue.lo)) = N3.frac (-8275756640518062682933173669798993) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((747127991001 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451895264551 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1451895264551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7017012811252054133481 : Int) * (-1451895264551 : Int) * (11023769708982465851282623037440000 : Int) = (-10187967671950557365672569561532031 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10187967671950557365672569561532031) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (1635731180505 : Int) * (8612320085142551446314549248 : Int) = (1493914868319427155341015625 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082P06AtanValue.hi) = N3.frac (1493914868319427155341015625) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10187967671950557365672569561532031 : Int) * 8612320085142551446314549248 + (1493914868319427155341015625 : Int) * 11023769708982465851282623037440000) * (11023769708982465851282623037440000 : Int) = (-8275756640501690606836069561532031 : Int) * 11023769708982465851282623037440000 * 8612320085142551446314549248 := rfl
  have hBridge77 : ((q11EdgeS001G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P06AtanValue.hi)) = N3.frac (-8275756640501690606836069561532031) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11023769708982465851282623037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-825424595679 : Int) * 11023769708982465851282623037440000 ≤ (-8275756640518062682933173669798993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1202993353528108327088555066130432 rfl
  have hInt80 : (-8275756640518062682933173669798993 : Int) * 1099511627776 < ((-825424595679 : Int)+1) * 11023769708982465851282623037440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9820776355454357524194067971309567 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P06AtanValue.lo))) = N3.frac (-825424595679) 1099511627776 := root129_rdn_cert (-825424595679 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11023769708982465851282623037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-825424595677 : Int)-1) * 11023769708982465851282623037440000 < (-8275756640501690606836069561532031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8180511684145121596150259011026943 rfl
  have hInt84 : (-8275756640501690606836069561532031 : Int) * 1099511627776 ≤ (-825424595677 : Int) * 11023769708982465851282623037440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2843258024837344255132364026413056 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P06AtanValue.hi))) = N3.frac (-825424595677) 1099511627776 := root129_rup_cert (-825424595677 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082P06.g.lo = N3.frac (-825424595679) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-825424595679 : Int) * 1099511627776 = (-825424595679 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P06AtanValue.lo))) = q11EdgeS001G026082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082P06.g.hi = N3.frac (-825424595677) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-825424595677 : Int) * 1099511627776 = (-825424595677 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P06AtanValue.hi))) = q11EdgeS001G026082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082P06.l.lo = N3.frac (747127990999) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747127990999 : Int) * 2199023255552 = (747127990999 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.lo) = q11EdgeS001G026082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082P06.l.hi = N3.frac (747127991001) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (747127991001 : Int) * 2199023255552 = (747127991001 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P06LogValue.hi) = q11EdgeS001G026082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082P06.a.lo = N3.frac (1635731180503) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1635731180503 : Int) * 1099511627776 = (1635731180503 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G026082P06AtanValue.lo = q11EdgeS001G026082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082P06.a.hi = N3.frac (1635731180505) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1635731180505 : Int) * 1099511627776 = (1635731180505 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G026082P06AtanValue.hi = q11EdgeS001G026082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082P06_exact : edge (q11EdgeS001G026082X - pinnedEdge 6) q11EdgeS001G026082Y = q11EdgeS001G026082P06 := by
  rw [q11EdgeS001G026082P06U_exact]
  exact q11EdgeS001G026082P06AtU_exact

end Li2Lean.P0.Q11Data
end
