/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G009.Coordinates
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
def q11EdgeS001G009082P07U : Rat := ((799725084176527454987 : Rat) / 625901753312007955625)
def q11EdgeS001G009082P07LogArgument : Rat := ((642515763100841998624895592680187311170169 : Rat) / 391753004799045661848616385623291969140625)
def q11EdgeS001G009082P07AtanArgument : Rat := ((799725084176527454987 : Rat) / 54364996456250000000)
theorem q11EdgeS001G009082P07U_exact : q11EdgeS001G009082X - pinnedEdge 7 = q11EdgeS001G009082P07U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625901753312007955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 32 - (36 : Int) * 5007214026496063645000) * (625901753312007955625 : Int) = (799725084176527454987 : Int) * 5007214026496063645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G009082X - pinnedEdge 7) = N3.frac (799725084176527454987) (625901753312007955625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082P07U = N3.frac (799725084176527454987) (625901753312007955625) := rfl
  have hInt9 : (625901753312007955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625901753312007955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (799725084176527454987 : Int) * 625901753312007955625 = (799725084176527454987 : Int) * 625901753312007955625 := rfl
  have hBridge12 : (q11EdgeS001G009082X - pinnedEdge 7) = q11EdgeS001G009082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082P07LogArgument_exact : q11EdgeS001G009082P07U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082P07LogArgument := by
  have hBridge1 : q11EdgeS001G009082P07U = N3.frac (799725084176527454987) (625901753312007955625) := rfl
  have hInt2 : (625901753312007955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625901753312007955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391753004799045661848616385623291969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (799725084176527454987 : Int) * (799725084176527454987 : Int) * (391753004799045661848616385623291969140625 : Int) = (639560210261153923566731530180187311170169 : Int) * 625901753312007955625 * 625901753312007955625 := rfl
  have hBridge6 : (q11EdgeS001G009082P07U * q11EdgeS001G009082P07U) = N3.frac (639560210261153923566731530180187311170169) (391753004799045661848616385623291969140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07U ^ 2) = (q11EdgeS001G009082P07U * q11EdgeS001G009082P07U) := pow_two q11EdgeS001G009082P07U
  have hBridge8 : (q11EdgeS001G009082P07U ^ 2) = N3.frac (639560210261153923566731530180187311170169) (391753004799045661848616385623291969140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt10 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86983994330000000 : Int) * (86983994330000000 : Int) * (1002887692285556894332457947195627441 : Int) = (7566215269601472148900000000000000 : Int) * 1001442805299212729 * 1001442805299212729 := rfl
  have hBridge14 : (q11EdgeS001G009082Y * q11EdgeS001G009082Y) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G009082Y ^ 2) = (q11EdgeS001G009082Y * q11EdgeS001G009082Y) := pow_two q11EdgeS001G009082Y
  have hBridge16 : (q11EdgeS001G009082Y ^ 2) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := hBridge15.trans hBridge14
  have hInt17 : (391753004799045661848616385623291969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391753004799045661848616385623291969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((639560210261153923566731530180187311170169 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 391753004799045661848616385623291969140625) * (391753004799045661848616385623291969140625 : Int) = (642515763100841998624895592680187311170169 : Int) * 391753004799045661848616385623291969140625 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082P07U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (642515763100841998624895592680187311170169) (391753004799045661848616385623291969140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082P07LogArgument = N3.frac (642515763100841998624895592680187311170169) (391753004799045661848616385623291969140625) := rfl
  have hInt23 : (391753004799045661848616385623291969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391753004799045661848616385623291969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (642515763100841998624895592680187311170169 : Int) * 391753004799045661848616385623291969140625 = (642515763100841998624895592680187311170169 : Int) * 391753004799045661848616385623291969140625 := rfl
  have hBridge26 : ((q11EdgeS001G009082P07U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082P07AtanArgument_exact : q11EdgeS001G009082P07U / q11EdgeS001G009082Y = q11EdgeS001G009082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G009082P07U = N3.frac (799725084176527454987) (625901753312007955625) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (625901753312007955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54364996456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (799725084176527454987 : Int) * 1001442805299212729 * (54364996456250000000 : Int) = (799725084176527454987 : Int) * 625901753312007955625 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082P07U / q11EdgeS001G009082Y) = N3.frac (799725084176527454987) (54364996456250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082P07AtanArgument = N3.frac (799725084176527454987) (54364996456250000000) := rfl
  have hInt10 : (54364996456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54364996456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799725084176527454987 : Int) * 54364996456250000000 = (799725084176527454987 : Int) * 54364996456250000000 := rfl
  have hBridge13 : (q11EdgeS001G009082P07U / q11EdgeS001G009082Y) = q11EdgeS001G009082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082P07LogK : Int := 1
def q11EdgeS001G009082P07LogDown : Rat := ((450828419887 : Rat) / 549755813888)
def q11EdgeS001G009082P07LogUp : Rat := ((901656839775 : Rat) / 1099511627776)
def q11EdgeS001G009082P07LogY : Rat := ((-98927394001 : Rat) / 1000584233775)
theorem q11EdgeS001G009082P07LogK_exact : logRed q11EdgeS001G009082P07LogArgument = q11EdgeS001G009082P07LogK := by
  have hBridge1 : q11EdgeS001G009082P07LogArgument = N3.frac (642515763100841998624895592680187311170169) (391753004799045661848616385623291969140625) := rfl
  have hInt2 : (391753004799045661848616385623291969140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (84140983990517806072555047831511057490429 : Int) * 642515763100841998624895592680187311170169 + (-137999984363757397210987708853435475607380 : Int) * 391753004799045661848616385623291969140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082P07LogArgument.num = (642515763100841998624895592680187311170169 : Int) ∧ q11EdgeS001G009082P07LogArgument.den = (391753004799045661848616385623291969140625 : Nat) := N3.canonical hInt2 (84140983990517806072555047831511057490429) (-137999984363757397210987708853435475607380) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 642515763100841998624895592680187311170169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (642515763100841998624895592680187311170169 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 642515763100841998624895592680187311170169 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391753004799045661848616385623291969140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391753004799045661848616385623291969140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391753004799045661848616385623291969140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (391753004799045661848616385623291969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391753004799045661848616385623291969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (642515763100841998624895592680187311170169 : Int) * 1 * (391753004799045661848616385623291969140625 : Int) = (642515763100841998624895592680187311170169 : Int) * 391753004799045661848616385623291969140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082P07LogArgument / pow2z (0 : Int)) = N3.frac (642515763100841998624895592680187311170169) (391753004799045661848616385623291969140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391753004799045661848616385623291969140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391753004799045661848616385623291969140624 rfl
  have hInt41 : (4 : Int) * 391753004799045661848616385623291969140625 < (642515763100841998624895592680187311170169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360535270106343348480221235547394056948006 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G009082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G009082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 642515763100841998624895592680187311170169 : Int) - (Nat.log2 391753004799045661848616385623291969140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G009082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G009082P07LogDown_exact : rdn (q11EdgeS001G009082P07LogArgument / pow2z q11EdgeS001G009082P07LogK) = q11EdgeS001G009082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G009082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P07LogArgument = N3.frac (642515763100841998624895592680187311170169) (391753004799045661848616385623291969140625) := rfl
  have hInt10 : (391753004799045661848616385623291969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783506009598091323697232771246583938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642515763100841998624895592680187311170169 : Int) * 1 * (783506009598091323697232771246583938281250 : Int) = (642515763100841998624895592680187311170169 : Int) * 391753004799045661848616385623291969140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P07LogArgument / pow2z q11EdgeS001G009082P07LogK) = N3.frac (642515763100841998624895592680187311170169) (783506009598091323697232771246583938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783506009598091323697232771246583938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901656839774 : Int) * 783506009598091323697232771246583938281250 ≤ (642515763100841998624895592680187311170169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593248357148728634777892805594208324576644 rfl
  have hInt18 : (642515763100841998624895592680187311170169 : Int) * 1099511627776 < ((901656839774 : Int)+1) * 783506009598091323697232771246583938281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190257652449362688919339965652375613704605 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082P07LogArgument / pow2z q11EdgeS001G009082P07LogK)) = N3.frac (901656839774) 1099511627776 := root129_rdn_cert (901656839774 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P07LogDown = N3.frac (450828419887) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901656839774 : Int) * 549755813888 = (450828419887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082P07LogArgument / pow2z q11EdgeS001G009082P07LogK)) = q11EdgeS001G009082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P07LogUp_exact : rup (q11EdgeS001G009082P07LogArgument / pow2z q11EdgeS001G009082P07LogK) = q11EdgeS001G009082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G009082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P07LogArgument = N3.frac (642515763100841998624895592680187311170169) (391753004799045661848616385623291969140625) := rfl
  have hInt10 : (391753004799045661848616385623291969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783506009598091323697232771246583938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642515763100841998624895592680187311170169 : Int) * 1 * (783506009598091323697232771246583938281250 : Int) = (642515763100841998624895592680187311170169 : Int) * 391753004799045661848616385623291969140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P07LogArgument / pow2z q11EdgeS001G009082P07LogK) = N3.frac (642515763100841998624895592680187311170169) (783506009598091323697232771246583938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783506009598091323697232771246583938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901656839775 : Int)-1) * 783506009598091323697232771246583938281250 < (642515763100841998624895592680187311170169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593248357148728634777892805594208324576643 rfl
  have hInt18 : (642515763100841998624895592680187311170169 : Int) * 1099511627776 ≤ (901656839775 : Int) * 783506009598091323697232771246583938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190257652449362688919339965652375613704606 rfl
  have hBridge19 : (rup (q11EdgeS001G009082P07LogArgument / pow2z q11EdgeS001G009082P07LogK)) = N3.frac (901656839775) 1099511627776 := root129_rup_cert (901656839775 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P07LogUp = N3.frac (901656839775) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901656839775 : Int) * 1099511627776 = (901656839775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082P07LogArgument / pow2z q11EdgeS001G009082P07LogK)) = q11EdgeS001G009082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P07LogY_exact : logCoordinate q11EdgeS001G009082P07LogDown = q11EdgeS001G009082P07LogY := by
  have hBridge1 : q11EdgeS001G009082P07LogDown = N3.frac (450828419887) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((450828419887 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98927394001 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082P07LogDown - (1 : Rat)) = N3.frac (-98927394001) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((450828419887 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000584233775 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082P07LogDown + (1 : Rat)) = N3.frac (1000584233775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98927394001 : Int) * 549755813888 * (1000584233775 : Int) = (-98927394001 : Int) * 549755813888 * (1000584233775 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082P07LogDown - (1 : Rat)) / (q11EdgeS001G009082P07LogDown + (1 : Rat))) = N3.frac (-98927394001) (1000584233775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082P07LogDown = ((q11EdgeS001G009082P07LogDown - (1 : Rat)) / (q11EdgeS001G009082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082P07LogDown = N3.frac (-98927394001) (1000584233775) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt23 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98927394001 : Int) * 1000584233775 = (-98927394001 : Int) * 1000584233775 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082P07LogDown = q11EdgeS001G009082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082P07LogH0 : Rat := ((11100700245267040189723864382578859728305129169379028023560157719741672949464220870849635028016477226790390168123825551876 : Rat) / 11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875)
def q11EdgeS001G009082P07LogH1 : Rat := ((3705597459600559691999673054539812839584260258333928352509735794696523294267255775219455959467001 : Rat) / 11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875)
def q11EdgeS001G009082P07LogH2 : Rat := ((2223256254856057537948646913205844710670785803901389183923188760681913376 : Rat) / 11038615792342881272825738214652942586578070869185595791897177639404296875)
def q11EdgeS001G009082P07LogH3 : Rat := ((1587175312050222568273797990478008806878102266001 : Rat) / 11025728822596439308513748387560348709135316796875)
def q11EdgeS001G009082P07LogH4 : Rat := ((1233437395691622686149876 : Rat) / 11012856897670142358256875)
def q11EdgeS001G009082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P07LogP1 : Rat := ((9786629283829090788001 : Rat) / 1001168808879103850750625)
def q11EdgeS001G009082P07LogP2 : Rat := ((95778112739101102457919654801314119125576001 : Rat) / 1002338983872403573501249853414577155375937890625)
def q11EdgeS001G009082P07LogP3 : Rat := ((937344882882370939376369718501036749658079871744788274742104364001 : Rat) / 1003510526576625570256885292241176598779824624471417799263379785400390625)
def q11EdgeS001G009082P07LogP4 : Rat := ((9173446879863960887346647623635450089493643817679906440407611367245114233485570027152001 : Rat) / 1004683438590362511018705049658683342009559272736879302315234678835427203695356641357574462890625)
def q11EdgeS001G009082P07LogP5 : Rat := ((89777123868127242978785091917124334031049054615534676614274479469026203452217395546030690433319402474893940001 : Rat) / 1005857721514075515094650562694466699371971971482847825800931204398684227812564005727011122097787281532859897613525390625)
def q11EdgeS001G009082P07LogP6 : Rat := ((878615429465765692878523329409392142963337938997552774347073647701223669107665485625093996435450115951950581077063935617328704728001 : Rat) / 1007033376950096334959570877751291851193225655036119958641258132917875649741349377943481342821227535317636355725957875713024568617343902587890625)
theorem q11EdgeS001G009082P07LogH6_exact : hsum (q11EdgeS001G009082P07LogY ^ 2) 6 0 = q11EdgeS001G009082P07LogH6 := by
  have hBridge1 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt2 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge6 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge8 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082P07LogH5_exact : hsum (q11EdgeS001G009082P07LogY ^ 2) 5 1 = q11EdgeS001G009082P07LogH5 := by
  have hBridge1 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt2 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge6 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge8 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9786629283829090788001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1001168808879103850750625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH6)) = q11EdgeS001G009082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P07LogY ^ 2) 5 0 q11EdgeS001G009082P07LogH6 q11EdgeS001G009082P07LogH5 q11EdgeS001G009082P07LogH6_exact hBridge32
theorem q11EdgeS001G009082P07LogH4_exact : hsum (q11EdgeS001G009082P07LogY ^ 2) 4 2 = q11EdgeS001G009082P07LogH4 := by
  have hBridge1 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt2 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge6 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge8 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P07LogH4 = N3.frac (1233437395691622686149876) (11012856897670142358256875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11012856897670142358256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9786629283829090788001 : Int) * (1 : Int) * (11012856897670142358256875 : Int) = (9786629283829090788001 : Int) * 1001168808879103850750625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH5) = N3.frac (9786629283829090788001) (11012856897670142358256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11012856897670142358256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11012856897670142358256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11012856897670142358256875 + (9786629283829090788001 : Int) * 9) * (11012856897670142358256875 : Int) = (1233437395691622686149876 : Int) * 9 * 11012856897670142358256875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH5)) = N3.frac (1233437395691622686149876) (11012856897670142358256875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11012856897670142358256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11012856897670142358256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1233437395691622686149876 : Int) * 11012856897670142358256875 = (1233437395691622686149876 : Int) * 11012856897670142358256875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH5)) = q11EdgeS001G009082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P07LogY ^ 2) 4 1 q11EdgeS001G009082P07LogH5 q11EdgeS001G009082P07LogH4 q11EdgeS001G009082P07LogH5_exact hBridge32
theorem q11EdgeS001G009082P07LogH3_exact : hsum (q11EdgeS001G009082P07LogY ^ 2) 3 3 = q11EdgeS001G009082P07LogH3 := by
  have hBridge1 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt2 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge6 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge8 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P07LogH3 = N3.frac (1587175312050222568273797990478008806878102266001) (11025728822596439308513748387560348709135316796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P07LogH4 = N3.frac (1233437395691622686149876) (11012856897670142358256875) := rfl
  have hInt19 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11012856897670142358256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11025728822596439308513748387560348709135316796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9786629283829090788001 : Int) * (1233437395691622686149876 : Int) * (11025728822596439308513748387560348709135316796875 : Int) = (12071194536445524200405363683673277001628437876 : Int) * 1001168808879103850750625 * 11012856897670142358256875 := rfl
  have hBridge23 : ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH4) = N3.frac (12071194536445524200405363683673277001628437876) (11025728822596439308513748387560348709135316796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11025728822596439308513748387560348709135316796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11025728822596439308513748387560348709135316796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11025728822596439308513748387560348709135316796875 + (12071194536445524200405363683673277001628437876 : Int) * 7) * (11025728822596439308513748387560348709135316796875 : Int) = (1587175312050222568273797990478008806878102266001 : Int) * 7 * 11025728822596439308513748387560348709135316796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH4)) = N3.frac (1587175312050222568273797990478008806878102266001) (11025728822596439308513748387560348709135316796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11025728822596439308513748387560348709135316796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11025728822596439308513748387560348709135316796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1587175312050222568273797990478008806878102266001 : Int) * 11025728822596439308513748387560348709135316796875 = (1587175312050222568273797990478008806878102266001 : Int) * 11025728822596439308513748387560348709135316796875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH4)) = q11EdgeS001G009082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P07LogY ^ 2) 3 2 q11EdgeS001G009082P07LogH4 q11EdgeS001G009082P07LogH3 q11EdgeS001G009082P07LogH4_exact hBridge32
theorem q11EdgeS001G009082P07LogH2_exact : hsum (q11EdgeS001G009082P07LogY ^ 2) 2 4 = q11EdgeS001G009082P07LogH2 := by
  have hBridge1 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt2 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge6 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge8 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P07LogH2 = N3.frac (2223256254856057537948646913205844710670785803901389183923188760681913376) (11038615792342881272825738214652942586578070869185595791897177639404296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P07LogH3 = N3.frac (1587175312050222568273797990478008806878102266001) (11025728822596439308513748387560348709135316796875) := rfl
  have hInt19 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11025728822596439308513748387560348709135316796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11038615792342881272825738214652942586578070869185595791897177639404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9786629283829090788001 : Int) * (1587175312050222568273797990478008806878102266001 : Int) * (11038615792342881272825738214652942586578070869185595791897177639404296875 : Int) = (15533096387481283383499270275256193355171630064270025543753232801054001 : Int) * 1001168808879103850750625 * 11025728822596439308513748387560348709135316796875 := rfl
  have hBridge23 : ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH3) = N3.frac (15533096387481283383499270275256193355171630064270025543753232801054001) (11038615792342881272825738214652942586578070869185595791897177639404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11038615792342881272825738214652942586578070869185595791897177639404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11038615792342881272825738214652942586578070869185595791897177639404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11038615792342881272825738214652942586578070869185595791897177639404296875 + (15533096387481283383499270275256193355171630064270025543753232801054001 : Int) * 5) * (11038615792342881272825738214652942586578070869185595791897177639404296875 : Int) = (2223256254856057537948646913205844710670785803901389183923188760681913376 : Int) * 5 * 11038615792342881272825738214652942586578070869185595791897177639404296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH3)) = N3.frac (2223256254856057537948646913205844710670785803901389183923188760681913376) (11038615792342881272825738214652942586578070869185595791897177639404296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11038615792342881272825738214652942586578070869185595791897177639404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11038615792342881272825738214652942586578070869185595791897177639404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2223256254856057537948646913205844710670785803901389183923188760681913376 : Int) * 11038615792342881272825738214652942586578070869185595791897177639404296875 = (2223256254856057537948646913205844710670785803901389183923188760681913376 : Int) * 11038615792342881272825738214652942586578070869185595791897177639404296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH3)) = q11EdgeS001G009082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P07LogY ^ 2) 2 3 q11EdgeS001G009082P07LogH3 q11EdgeS001G009082P07LogH2 q11EdgeS001G009082P07LogH3_exact hBridge32
theorem q11EdgeS001G009082P07LogH1_exact : hsum (q11EdgeS001G009082P07LogY ^ 2) 1 5 = q11EdgeS001G009082P07LogH1 := by
  have hBridge1 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt2 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge6 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge8 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P07LogH1 = N3.frac (3705597459600559691999673054539812839584260258333928352509735794696523294267255775219455959467001) (11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P07LogH2 = N3.frac (2223256254856057537948646913205844710670785803901389183923188760681913376) (11038615792342881272825738214652942586578070869185595791897177639404296875) := rfl
  have hInt19 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11038615792342881272825738214652942586578070869185595791897177639404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9786629283829090788001 : Int) * (2223256254856057537948646913205844710670785803901389183923188760681913376 : Int) * (11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 : Int) = (21758184769230484931087872457973918882542924965370910687208638966623547384281423575016262201376 : Int) * 1001168808879103850750625 * 11038615792342881272825738214652942586578070869185595791897177639404296875 := rfl
  have hBridge23 : ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH2) = N3.frac (21758184769230484931087872457973918882542924965370910687208638966623547384281423575016262201376) (11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 + (21758184769230484931087872457973918882542924965370910687208638966623547384281423575016262201376 : Int) * 3) * (11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 : Int) = (3705597459600559691999673054539812839584260258333928352509735794696523294267255775219455959467001 : Int) * 3 * 11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH2)) = N3.frac (3705597459600559691999673054539812839584260258333928352509735794696523294267255775219455959467001) (11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3705597459600559691999673054539812839584260258333928352509735794696523294267255775219455959467001 : Int) * 11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 = (3705597459600559691999673054539812839584260258333928352509735794696523294267255775219455959467001 : Int) * 11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH2)) = q11EdgeS001G009082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P07LogY ^ 2) 1 4 q11EdgeS001G009082P07LogH2 q11EdgeS001G009082P07LogH1 q11EdgeS001G009082P07LogH2_exact hBridge32
theorem q11EdgeS001G009082P07LogH0_exact : hsum (q11EdgeS001G009082P07LogY ^ 2) 0 6 = q11EdgeS001G009082P07LogH0 := by
  have hBridge1 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt2 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge6 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge8 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P07LogH0 = N3.frac (11100700245267040189723864382578859728305129169379028023560157719741672949464220870849635028016477226790390168123825551876) (11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P07LogH1 = N3.frac (3705597459600559691999673054539812839584260258333928352509735794696523294267255775219455959467001) (11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875) := rfl
  have hInt19 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9786629283829090788001 : Int) * (3705597459600559691999673054539812839584260258333928352509735794696523294267255775219455959467001 : Int) * (11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 : Int) = (36265308612209523682708192939726035213437483067701939749914471356146443526016807852512684940817129928931294375046255001 : Int) * 1001168808879103850750625 * 11051517824493987621205755546245516762105152000105672325467581467189699240648923054933319091796875 := rfl
  have hBridge23 : ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH1) = N3.frac (36265308612209523682708192939726035213437483067701939749914471356146443526016807852512684940817129928931294375046255001) (11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 + (36265308612209523682708192939726035213437483067701939749914471356146443526016807852512684940817129928931294375046255001 : Int) * 1) * (11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 : Int) = (11100700245267040189723864382578859728305129169379028023560157719741672949464220870849635028016477226790390168123825551876 : Int) * 1 * 11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH1)) = N3.frac (11100700245267040189723864382578859728305129169379028023560157719741672949464220870849635028016477226790390168123825551876) (11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11100700245267040189723864382578859728305129169379028023560157719741672949464220870849635028016477226790390168123825551876 : Int) * 11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 = (11100700245267040189723864382578859728305129169379028023560157719741672949464220870849635028016477226790390168123825551876 : Int) * 11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P07LogY ^ 2) * q11EdgeS001G009082P07LogH1)) = q11EdgeS001G009082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P07LogY ^ 2) 0 5 q11EdgeS001G009082P07LogH1 q11EdgeS001G009082P07LogH0 q11EdgeS001G009082P07LogH1_exact hBridge32
theorem q11EdgeS001G009082P07LogP0_exact : (q11EdgeS001G009082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P07LogP0 := by
  have hBridge1 : q11EdgeS001G009082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082P07LogP1_exact : (q11EdgeS001G009082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P07LogP1 := by
  have hBridge1 : q11EdgeS001G009082P07LogP1 = N3.frac (9786629283829090788001) (1001168808879103850750625) := rfl
  have hBridge2 : q11EdgeS001G009082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt4 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge8 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge10 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9786629283829090788001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1 * 1001168808879103850750625 := rfl
  have hBridge15 : (q11EdgeS001G009082P07LogP0 * (q11EdgeS001G009082P07LogY ^ 2)) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9786629283829090788001 : Int) * 1001168808879103850750625 = (9786629283829090788001 : Int) * 1001168808879103850750625 := rfl
  have hBridge19 : (q11EdgeS001G009082P07LogP0 * (q11EdgeS001G009082P07LogY ^ 2)) = q11EdgeS001G009082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P07LogY ^ 2) 0 q11EdgeS001G009082P07LogP0 q11EdgeS001G009082P07LogP1 q11EdgeS001G009082P07LogP0_exact hBridge19
theorem q11EdgeS001G009082P07LogP2_exact : (q11EdgeS001G009082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P07LogP2 := by
  have hBridge1 : q11EdgeS001G009082P07LogP2 = N3.frac (95778112739101102457919654801314119125576001) (1002338983872403573501249853414577155375937890625) := rfl
  have hBridge2 : q11EdgeS001G009082P07LogP1 = N3.frac (9786629283829090788001) (1001168808879103850750625) := rfl
  have hBridge3 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt4 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge8 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge10 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge9.trans hBridge8
  have hInt11 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002338983872403573501249853414577155375937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9786629283829090788001 : Int) * (9786629283829090788001 : Int) * (1002338983872403573501249853414577155375937890625 : Int) = (95778112739101102457919654801314119125576001 : Int) * 1001168808879103850750625 * 1001168808879103850750625 := rfl
  have hBridge15 : (q11EdgeS001G009082P07LogP1 * (q11EdgeS001G009082P07LogY ^ 2)) = N3.frac (95778112739101102457919654801314119125576001) (1002338983872403573501249853414577155375937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002338983872403573501249853414577155375937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002338983872403573501249853414577155375937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95778112739101102457919654801314119125576001 : Int) * 1002338983872403573501249853414577155375937890625 = (95778112739101102457919654801314119125576001 : Int) * 1002338983872403573501249853414577155375937890625 := rfl
  have hBridge19 : (q11EdgeS001G009082P07LogP1 * (q11EdgeS001G009082P07LogY ^ 2)) = q11EdgeS001G009082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P07LogY ^ 2) 1 q11EdgeS001G009082P07LogP1 q11EdgeS001G009082P07LogP2 q11EdgeS001G009082P07LogP1_exact hBridge19
theorem q11EdgeS001G009082P07LogP3_exact : (q11EdgeS001G009082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P07LogP3 := by
  have hBridge1 : q11EdgeS001G009082P07LogP3 = N3.frac (937344882882370939376369718501036749658079871744788274742104364001) (1003510526576625570256885292241176598779824624471417799263379785400390625) := rfl
  have hBridge2 : q11EdgeS001G009082P07LogP2 = N3.frac (95778112739101102457919654801314119125576001) (1002338983872403573501249853414577155375937890625) := rfl
  have hBridge3 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt4 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge8 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge10 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge9.trans hBridge8
  have hInt11 : (1002338983872403573501249853414577155375937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003510526576625570256885292241176598779824624471417799263379785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95778112739101102457919654801314119125576001 : Int) * (9786629283829090788001 : Int) * (1003510526576625570256885292241176598779824624471417799263379785400390625 : Int) = (937344882882370939376369718501036749658079871744788274742104364001 : Int) * 1002338983872403573501249853414577155375937890625 * 1001168808879103850750625 := rfl
  have hBridge15 : (q11EdgeS001G009082P07LogP2 * (q11EdgeS001G009082P07LogY ^ 2)) = N3.frac (937344882882370939376369718501036749658079871744788274742104364001) (1003510526576625570256885292241176598779824624471417799263379785400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003510526576625570256885292241176598779824624471417799263379785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003510526576625570256885292241176598779824624471417799263379785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (937344882882370939376369718501036749658079871744788274742104364001 : Int) * 1003510526576625570256885292241176598779824624471417799263379785400390625 = (937344882882370939376369718501036749658079871744788274742104364001 : Int) * 1003510526576625570256885292241176598779824624471417799263379785400390625 := rfl
  have hBridge19 : (q11EdgeS001G009082P07LogP2 * (q11EdgeS001G009082P07LogY ^ 2)) = q11EdgeS001G009082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P07LogY ^ 2) 2 q11EdgeS001G009082P07LogP2 q11EdgeS001G009082P07LogP3 q11EdgeS001G009082P07LogP2_exact hBridge19
theorem q11EdgeS001G009082P07LogP4_exact : (q11EdgeS001G009082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P07LogP4 := by
  have hBridge1 : q11EdgeS001G009082P07LogP4 = N3.frac (9173446879863960887346647623635450089493643817679906440407611367245114233485570027152001) (1004683438590362511018705049658683342009559272736879302315234678835427203695356641357574462890625) := rfl
  have hBridge2 : q11EdgeS001G009082P07LogP3 = N3.frac (937344882882370939376369718501036749658079871744788274742104364001) (1003510526576625570256885292241176598779824624471417799263379785400390625) := rfl
  have hBridge3 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt4 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge8 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge10 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge9.trans hBridge8
  have hInt11 : (1003510526576625570256885292241176598779824624471417799263379785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1004683438590362511018705049658683342009559272736879302315234678835427203695356641357574462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (937344882882370939376369718501036749658079871744788274742104364001 : Int) * (9786629283829090788001 : Int) * (1004683438590362511018705049658683342009559272736879302315234678835427203695356641357574462890625 : Int) = (9173446879863960887346647623635450089493643817679906440407611367245114233485570027152001 : Int) * 1003510526576625570256885292241176598779824624471417799263379785400390625 * 1001168808879103850750625 := rfl
  have hBridge15 : (q11EdgeS001G009082P07LogP3 * (q11EdgeS001G009082P07LogY ^ 2)) = N3.frac (9173446879863960887346647623635450089493643817679906440407611367245114233485570027152001) (1004683438590362511018705049658683342009559272736879302315234678835427203695356641357574462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1004683438590362511018705049658683342009559272736879302315234678835427203695356641357574462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1004683438590362511018705049658683342009559272736879302315234678835427203695356641357574462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9173446879863960887346647623635450089493643817679906440407611367245114233485570027152001 : Int) * 1004683438590362511018705049658683342009559272736879302315234678835427203695356641357574462890625 = (9173446879863960887346647623635450089493643817679906440407611367245114233485570027152001 : Int) * 1004683438590362511018705049658683342009559272736879302315234678835427203695356641357574462890625 := rfl
  have hBridge19 : (q11EdgeS001G009082P07LogP3 * (q11EdgeS001G009082P07LogY ^ 2)) = q11EdgeS001G009082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P07LogY ^ 2) 3 q11EdgeS001G009082P07LogP3 q11EdgeS001G009082P07LogP4 q11EdgeS001G009082P07LogP3_exact hBridge19
theorem q11EdgeS001G009082P07LogP5_exact : (q11EdgeS001G009082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P07LogP5 := by
  have hBridge1 : q11EdgeS001G009082P07LogP5 = N3.frac (89777123868127242978785091917124334031049054615534676614274479469026203452217395546030690433319402474893940001) (1005857721514075515094650562694466699371971971482847825800931204398684227812564005727011122097787281532859897613525390625) := rfl
  have hBridge2 : q11EdgeS001G009082P07LogP4 = N3.frac (9173446879863960887346647623635450089493643817679906440407611367245114233485570027152001) (1004683438590362511018705049658683342009559272736879302315234678835427203695356641357574462890625) := rfl
  have hBridge3 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt4 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge8 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge10 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge9.trans hBridge8
  have hInt11 : (1004683438590362511018705049658683342009559272736879302315234678835427203695356641357574462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1005857721514075515094650562694466699371971971482847825800931204398684227812564005727011122097787281532859897613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9173446879863960887346647623635450089493643817679906440407611367245114233485570027152001 : Int) * (9786629283829090788001 : Int) * (1005857721514075515094650562694466699371971971482847825800931204398684227812564005727011122097787281532859897613525390625 : Int) = (89777123868127242978785091917124334031049054615534676614274479469026203452217395546030690433319402474893940001 : Int) * 1004683438590362511018705049658683342009559272736879302315234678835427203695356641357574462890625 * 1001168808879103850750625 := rfl
  have hBridge15 : (q11EdgeS001G009082P07LogP4 * (q11EdgeS001G009082P07LogY ^ 2)) = N3.frac (89777123868127242978785091917124334031049054615534676614274479469026203452217395546030690433319402474893940001) (1005857721514075515094650562694466699371971971482847825800931204398684227812564005727011122097787281532859897613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1005857721514075515094650562694466699371971971482847825800931204398684227812564005727011122097787281532859897613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1005857721514075515094650562694466699371971971482847825800931204398684227812564005727011122097787281532859897613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89777123868127242978785091917124334031049054615534676614274479469026203452217395546030690433319402474893940001 : Int) * 1005857721514075515094650562694466699371971971482847825800931204398684227812564005727011122097787281532859897613525390625 = (89777123868127242978785091917124334031049054615534676614274479469026203452217395546030690433319402474893940001 : Int) * 1005857721514075515094650562694466699371971971482847825800931204398684227812564005727011122097787281532859897613525390625 := rfl
  have hBridge19 : (q11EdgeS001G009082P07LogP4 * (q11EdgeS001G009082P07LogY ^ 2)) = q11EdgeS001G009082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P07LogY ^ 2) 4 q11EdgeS001G009082P07LogP4 q11EdgeS001G009082P07LogP5 q11EdgeS001G009082P07LogP4_exact hBridge19
theorem q11EdgeS001G009082P07LogP6_exact : (q11EdgeS001G009082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P07LogP6 := by
  have hBridge1 : q11EdgeS001G009082P07LogP6 = N3.frac (878615429465765692878523329409392142963337938997552774347073647701223669107665485625093996435450115951950581077063935617328704728001) (1007033376950096334959570877751291851193225655036119958641258132917875649741349377943481342821227535317636355725957875713024568617343902587890625) := rfl
  have hBridge2 : q11EdgeS001G009082P07LogP5 = N3.frac (89777123868127242978785091917124334031049054615534676614274479469026203452217395546030690433319402474893940001) (1005857721514075515094650562694466699371971971482847825800931204398684227812564005727011122097787281532859897613525390625) := rfl
  have hBridge3 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hInt4 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge8 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge10 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge9.trans hBridge8
  have hInt11 : (1005857721514075515094650562694466699371971971482847825800931204398684227812564005727011122097787281532859897613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1007033376950096334959570877751291851193225655036119958641258132917875649741349377943481342821227535317636355725957875713024568617343902587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89777123868127242978785091917124334031049054615534676614274479469026203452217395546030690433319402474893940001 : Int) * (9786629283829090788001 : Int) * (1007033376950096334959570877751291851193225655036119958641258132917875649741349377943481342821227535317636355725957875713024568617343902587890625 : Int) = (878615429465765692878523329409392142963337938997552774347073647701223669107665485625093996435450115951950581077063935617328704728001 : Int) * 1005857721514075515094650562694466699371971971482847825800931204398684227812564005727011122097787281532859897613525390625 * 1001168808879103850750625 := rfl
  have hBridge15 : (q11EdgeS001G009082P07LogP5 * (q11EdgeS001G009082P07LogY ^ 2)) = N3.frac (878615429465765692878523329409392142963337938997552774347073647701223669107665485625093996435450115951950581077063935617328704728001) (1007033376950096334959570877751291851193225655036119958641258132917875649741349377943481342821227535317636355725957875713024568617343902587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1007033376950096334959570877751291851193225655036119958641258132917875649741349377943481342821227535317636355725957875713024568617343902587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1007033376950096334959570877751291851193225655036119958641258132917875649741349377943481342821227535317636355725957875713024568617343902587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (878615429465765692878523329409392142963337938997552774347073647701223669107665485625093996435450115951950581077063935617328704728001 : Int) * 1007033376950096334959570877751291851193225655036119958641258132917875649741349377943481342821227535317636355725957875713024568617343902587890625 = (878615429465765692878523329409392142963337938997552774347073647701223669107665485625093996435450115951950581077063935617328704728001 : Int) * 1007033376950096334959570877751291851193225655036119958641258132917875649741349377943481342821227535317636355725957875713024568617343902587890625 := rfl
  have hBridge19 : (q11EdgeS001G009082P07LogP5 * (q11EdgeS001G009082P07LogY ^ 2)) = q11EdgeS001G009082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P07LogY ^ 2) 5 q11EdgeS001G009082P07LogP5 q11EdgeS001G009082P07LogP6 q11EdgeS001G009082P07LogP5_exact hBridge19
def q11EdgeS001G009082P07LogPositive : QI := ⟨((271997076019 : Rat) / 549755813888), ((543994152041 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082P07LogPositive_exact : logPos q11EdgeS001G009082P07LogArgument q11EdgeS001G009082P07LogK = q11EdgeS001G009082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082P07LogArgument q11EdgeS001G009082P07LogK q11EdgeS001G009082P07LogDown q11EdgeS001G009082P07LogUp q11EdgeS001G009082P07LogY q11EdgeS001G009082P07LogH0 q11EdgeS001G009082P07LogP6 q11EdgeS001G009082P07LogPositive
    q11EdgeS001G009082P07LogDown_exact q11EdgeS001G009082P07LogUp_exact q11EdgeS001G009082P07LogY_exact q11EdgeS001G009082P07LogH0_exact q11EdgeS001G009082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P07LogDown = N3.frac (450828419887) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G009082P07LogUp = N3.frac (901656839775) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082P07LogY = N3.frac (-98927394001) (1000584233775) := rfl
  have hBridge7 : q11EdgeS001G009082P07LogH0 = N3.frac (11100700245267040189723864382578859728305129169379028023560157719741672949464220870849635028016477226790390168123825551876) (11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875) := rfl
  have hBridge8 : q11EdgeS001G009082P07LogP6 = N3.frac (878615429465765692878523329409392142963337938997552774347073647701223669107665485625093996435450115951950581077063935617328704728001) (1007033376950096334959570877751291851193225655036119958641258132917875649741349377943481342821227535317636355725957875713024568617343902587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (450828419887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450828419886 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000584233775 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000584233774 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98927394001 : Int) * 1 < (0 : Int) * 1000584233775 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98927394000 rfl
  have hBridge16 : q11EdgeS001G009082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G009082P07LogY) = N3.frac (98927394001) (1000584233775) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98927394001) (1000584233775))
  have hInt18 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98927394001 : Int) * (11100700245267040189723864382578859728305129169379028023560157719741672949464220870849635028016477226790390168123825551876 : Int) * (11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125 : Int) = (-1098163346850529820307914523167669456795353325288356969793156033466586215810530739943029180043636716134736760802502321325828316695876 : Int) * 1000584233775 * 11064434936654830666041156189639133693091691686311326083810243248385526505938204062997122343075660096861458873748779296875 := rfl
  have hBridge22 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogH0) = N3.frac (-1098163346850529820307914523167669456795353325288356969793156033466586215810530739943029180043636716134736760802502321325828316695876) (11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1098163346850529820307914523167669456795353325288356969793156033466586215810530739943029180043636716134736760802502321325828316695876 : Int) * (11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125 : Int) = (-2196326693701059640615829046335338913590706650576713939586312066933172431621061479886058360087273432269473521605004642651656633391752 : Int) * 1 * 11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogH0)) = N3.frac (-2196326693701059640615829046335338913590706650576713939586312066933172431621061479886058360087273432269473521605004642651656633391752) (11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1007033376950096334959570877751291851193225655036119958641258132917875649741349377943481342821227535317636355725957875713024568617343902587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1007621719861462887727957972317580551942575011514988558766047959027619711997178344264151164662786050230728924238140894948243369777734959946572780609130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98927394001 : Int) * (878615429465765692878523329409392142963337938997552774347073647701223669107665485625093996435450115951950581077063935617328704728001 : Int) * (1007621719861462887727957972317580551942575011514988558766047959027619711997178344264151164662786050230728924238140894948243369777734959946572780609130859375 : Int) = (86919134766117627640542437239553247156847851989322206282623600267503221843640875585742675558029463184559750318691598903083173935753946464122001 : Int) * 1000584233775 * 1007033376950096334959570877751291851193225655036119958641258132917875649741349377943481342821227535317636355725957875713024568617343902587890625 := rfl
  have hBridge32 : ((-q11EdgeS001G009082P07LogY) * q11EdgeS001G009082P07LogP6) = N3.frac (86919134766117627640542437239553247156847851989322206282623600267503221843640875585742675558029463184559750318691598903083173935753946464122001) (1007621719861462887727957972317580551942575011514988558766047959027619711997178344264151164662786050230728924238140894948243369777734959946572780609130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000584233775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98927394001 : Int) * (-98927394001 : Int) * (1001168808879103850750625 : Int) = (9786629283829090788001 : Int) * 1000584233775 * 1000584233775 := rfl
  have hBridge37 : (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) = N3.frac (9786629283829090788001) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G009082P07LogY ^ 2) = (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogY) := pow_two q11EdgeS001G009082P07LogY
  have hBridge39 : (q11EdgeS001G009082P07LogY ^ 2) = N3.frac (9786629283829090788001) (1001168808879103850750625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1001168808879103850750625 - (9786629283829090788001 : Int) * 1) * (1001168808879103850750625 : Int) = (991382179595274759962624 : Int) * 1 * 1001168808879103850750625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G009082P07LogY ^ 2)) = N3.frac (991382179595274759962624) (1001168808879103850750625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1007621719861462887727957972317580551942575011514988558766047959027619711997178344264151164662786050230728924238140894948243369777734959946572780609130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1001168808879103850750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (997772012056783150616011715862866908725417244255520259834439409331227677916526939171029279432118880310673494842846071756355562829250560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (991382179595274759962624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (86919134766117627640542437239553247156847851989322206282623600267503221843640875585742675558029463184559750318691598903083173935753946464122001 : Int) * 1001168808879103850750625 * (997772012056783150616011715862866908725417244255520259834439409331227677916526939171029279432118880310673494842846071756355562829250560000000000000000000000 : Int) = (86919134766117627640542437239553247156847851989322206282623600267503221843640875585742675558029463184559750318691598903083173935753946464122001 : Int) * 1007621719861462887727957972317580551942575011514988558766047959027619711997178344264151164662786050230728924238140894948243369777734959946572780609130859375 * (991382179595274759962624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G009082P07LogY) * q11EdgeS001G009082P07LogP6) / ((1 : Rat) - (q11EdgeS001G009082P07LogY ^ 2))) = N3.frac (86919134766117627640542437239553247156847851989322206282623600267503221843640875585742675558029463184559750318691598903083173935753946464122001) (997772012056783150616011715862866908725417244255520259834439409331227677916526939171029279432118880310673494842846071756355562829250560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (997772012056783150616011715862866908725417244255520259834439409331227677916526939171029279432118880310673494842846071756355562829250560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (498886006028391575308005857931433454362708622127760129917219704665613838958263469585514639716059440155336747421423035878177781414625280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (86919134766117627640542437239553247156847851989322206282623600267503221843640875585742675558029463184559750318691598903083173935753946464122001 : Int) * (498886006028391575308005857931433454362708622127760129917219704665613838958263469585514639716059440155336747421423035878177781414625280000000000000000000000 : Int) = (86919134766117627640542437239553247156847851989322206282623600267503221843640875585742675558029463184559750318691598903083173935753946464122001 : Int) * 1 * 997772012056783150616011715862866908725417244255520259834439409331227677916526939171029279432118880310673494842846071756355562829250560000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G009082P07LogY) * q11EdgeS001G009082P07LogP6) / ((1 : Rat) - (q11EdgeS001G009082P07LogY ^ 2)))) = N3.frac (86919134766117627640542437239553247156847851989322206282623600267503221843640875585742675558029463184559750318691598903083173935753946464122001) (498886006028391575308005857931433454362708622127760129917219704665613838958263469585514639716059440155336747421423035878177781414625280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G009082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G009082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G009082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G009082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901656839775 : Int) * 549755813888 - (450828419887 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G009082P07LogUp - q11EdgeS001G009082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901656839774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450828419887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (901656839774 : Int) = (1 : Int) * 1099511627776 * (450828419887 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G009082P07LogUp - q11EdgeS001G009082P07LogDown) / q11EdgeS001G009082P07LogDown) = N3.frac (1) (901656839774) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (498886006028391575308005857931433454362708622127760129917219704665613838958263469585514639716059440155336747421423035878177781414625280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1097549213262461465677612887449153599597958968681072285817883350264350445708179633088132207375330768341740844327130678931991119112175616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2196326693701059640615829046335338913590706650576713939586312066933172431621061479886058360087273432269473521605004642651656633391752 : Int) * 498886006028391575308005857931433454362708622127760129917219704665613838958263469585514639716059440155336747421423035878177781414625280000000000000000000000 - (86919134766117627640542437239553247156847851989322206282623600267503221843640875585742675558029463184559750318691598903083173935753946464122001 : Int) * 11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125) * (1097549213262461465677612887449153599597958968681072285817883350264350445708179633088132207375330768341740844327130678931991119112175616000000000000000000000 : Int) = (-217739914470655214747993397246501527310895816970652393724860850423236120657187165856111483858752352808912017740359856853939701745742910073512942627208056127 : Int) * 11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125 * 498886006028391575308005857931433454362708622127760129917219704665613838958263469585514639716059440155336747421423035878177781414625280000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P07LogY) * q11EdgeS001G009082P07LogP6) / ((1 : Rat) - (q11EdgeS001G009082P07LogY ^ 2))))) = N3.frac (-217739914470655214747993397246501527310895816970652393724860850423236120657187165856111483858752352808912017740359856853939701745742910073512942627208056127) (1097549213262461465677612887449153599597958968681072285817883350264350445708179633088132207375330768341740844327130678931991119112175616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G009082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1097549213262461465677612887449153599597958968681072285817883350264350445708179633088132207375330768341740844327130678931991119112175616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (219509842652492293135522577489830719919591793736214457163576670052870089141635926617626441475066153668348168865426135786398223822435123200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-217739914470655214747993397246501527310895816970652393724860850423236120657187165856111483858752352808912017740359856853939701745742910073512942627208056127 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1097549213262461465677612887449153599597958968681072285817883350264350445708179633088132207375330768341740844327130678931991119112175616000000000000000000000) * (219509842652492293135522577489830719919591793736214457163576670052870089141635926617626441475066153668348168865426135786398223822435123200000000000000000000 : Int) = (108604645645601216773148934050085391493988336821595928417150444171017759758592989763790110297597018184756344265529239162487474286854554422562643001190903949 : Int) * 1097549213262461465677612887449153599597958968681072285817883350264350445708179633088132207375330768341740844327130678931991119112175616000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P07LogY) * q11EdgeS001G009082P07LogP6) / ((1 : Rat) - (q11EdgeS001G009082P07LogY ^ 2))))) + ((q11EdgeS001G009082P07LogK : Rat) * L2.lo)) = N3.frac (108604645645601216773148934050085391493988336821595928417150444171017759758592989763790110297597018184756344265529239162487474286854554422562643001190903949) (219509842652492293135522577489830719919591793736214457163576670052870089141635926617626441475066153668348168865426135786398223822435123200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (498886006028391575308005857931433454362708622127760129917219704665613838958263469585514639716059440155336747421423035878177781414625280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2196326693701059640615829046335338913590706650576713939586312066933172431621061479886058360087273432269473521605004642651656633391752 : Int) * 498886006028391575308005857931433454362708622127760129917219704665613838958263469585514639716059440155336747421423035878177781414625280000000000000000000000 + (86919134766117627640542437239553247156847851989322206282623600267503221843640875585742675558029463184559750318691598903083173935753946464122001 : Int) * 11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125) * (1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 : Int) = (-362899857450454617591704132808138567645069637805270438626846387859320961360016919466665773343625141727427813503912989920895764517615573513659375437943198871 : Int) * 11070899153246114403633163178625171180056936336766355865673443673182199044744130899873567489676292034870465109518596794605255126953125 * 498886006028391575308005857931433454362708622127760129917219704665613838958263469585514639716059440155336747421423035878177781414625280000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P07LogY) * q11EdgeS001G009082P07LogP6) / ((1 : Rat) - (q11EdgeS001G009082P07LogY ^ 2))))) = N3.frac (-362899857450454617591704132808138567645069637805270438626846387859320961360016919466665773343625141727427813503912989920895764517615573513659375437943198871) (1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901656839774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-362899857450454617591704132808138567645069637805270438626846387859320961360016919466665773343625141727427813503912989920895764517615573513659375437943198871 : Int) * 901656839774 + (1 : Int) * 1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000) * (1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 : Int) = (-362899857448425853866882536921090931189251973102945264483513458116977912417424251428413464739768074083566117848816928513250263438718933513659375437943198871 : Int) * 1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 * 901656839774 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P07LogY) * q11EdgeS001G009082P07LogP6) / ((1 : Rat) - (q11EdgeS001G009082P07LogY ^ 2))))) + ((q11EdgeS001G009082P07LogUp - q11EdgeS001G009082P07LogDown) / q11EdgeS001G009082P07LogDown)) = N3.frac (-362899857448425853866882536921090931189251973102945264483513458116977912417424251428413464739768074083566117848816928513250263438718933513659375437943198871) (1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G009082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-362899857448425853866882536921090931189251973102945264483513458116977912417424251428413464739768074083566117848816928513250263438718933513659375437943198871 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000) * (1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 : Int) = (905038713716009643824510157595893979221606550173856717866838258961365407142525745280463844914307964859403667610152043877947759935185754595104205815848053609 : Int) * 1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P07LogY) * q11EdgeS001G009082P07LogP6) / ((1 : Rat) - (q11EdgeS001G009082P07LogY ^ 2))))) + ((q11EdgeS001G009082P07LogUp - q11EdgeS001G009082P07LogDown) / q11EdgeS001G009082P07LogDown)) + ((q11EdgeS001G009082P07LogK : Rat) * L2.hi)) = N3.frac (905038713716009643824510157595893979221606550173856717866838258961365407142525745280463844914307964859403667610152043877947759935185754595104205815848053609) (1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (219509842652492293135522577489830719919591793736214457163576670052870089141635926617626441475066153668348168865426135786398223822435123200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543994152038 : Int) * 219509842652492293135522577489830719919591793736214457163576670052870089141635926617626441475066153668348168865426135786398223822435123200000000000000000000 ≤ (108604645645601216773148934050085391493988336821595928417150444171017759758592989763790110297597018184756344265529239162487474286854554422562643001190903949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93314556822485849104052062531927360436513887258694741346375183997779798175280422045431060838055591237573645024661747875469966658970265968184707489856487424 rfl
  have hInt115 : (108604645645601216773148934050085391493988336821595928417150444171017759758592989763790110297597018184756344265529239162487474286854554422562643001190903949 : Int) * 1099511627776 < ((543994152038 : Int)+1) * 219509842652492293135522577489830719919591793736214457163576670052870089141635926617626441475066153668348168865426135786398223822435123200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126195285830006444031470514957903359483077906477519715817201486055090290966355504572195380637010562430774523840764387910928257163464857231815292510143512575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P07LogY) * q11EdgeS001G009082P07LogP6) / ((1 : Rat) - (q11EdgeS001G009082P07LogY ^ 2))))) + ((q11EdgeS001G009082P07LogK : Rat) * L2.lo))) = N3.frac (543994152038) 1099511627776 := root129_rdn_cert (543994152038 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543994152041 : Int)-1) * 1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 < (905038713716009643824510157595893979221606550173856717866838258961365407142525745280463844914307964859403667610152043877947759935185754595104205815848053609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50609632020171598643894859524249274192956792486831529975313645453397702349007209785544110813087642750891460632380879564612182648802736926819521512901443583 rfl
  have hInt119 : (905038713716009643824510157595893979221606550173856717866838258961365407142525745280463844914307964859403667610152043877947759935185754595104205815848053609 : Int) * 1099511627776 ≤ (543994152041 : Int) * 1829248688770769109462688145748589332663264947801787143029805583773917409513632721813553678958884613902901407211884464886651865186959360000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1778639056750597510818793286224340058470308155314955613054491938320519707164625512028009568145796971152009946579503585322039682538156623073180478487098556416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P07LogY) * q11EdgeS001G009082P07LogP6) / ((1 : Rat) - (q11EdgeS001G009082P07LogY ^ 2))))) + ((q11EdgeS001G009082P07LogUp - q11EdgeS001G009082P07LogDown) / q11EdgeS001G009082P07LogDown)) + ((q11EdgeS001G009082P07LogK : Rat) * L2.hi))) = N3.frac (543994152041) 1099511627776 := root129_rup_cert (543994152041 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G009082P07LogPositive.lo = N3.frac (271997076019) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G009082P07LogPositive.hi = N3.frac (543994152041) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543994152038 : Int) * 549755813888 = (271997076019 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G009082P07LogY) * q11EdgeS001G009082P07LogP6) / ((1 : Rat) - (q11EdgeS001G009082P07LogY ^ 2))))) + ((q11EdgeS001G009082P07LogK : Rat) * L2.lo))) = q11EdgeS001G009082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543994152041 : Int) * 1099511627776 = (543994152041 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G009082P07LogY * q11EdgeS001G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G009082P07LogY) * q11EdgeS001G009082P07LogP6) / ((1 : Rat) - (q11EdgeS001G009082P07LogY ^ 2))))) + ((q11EdgeS001G009082P07LogUp - q11EdgeS001G009082P07LogDown) / q11EdgeS001G009082P07LogDown)) + ((q11EdgeS001G009082P07LogK : Rat) * L2.hi))) = q11EdgeS001G009082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G009082P07LogValue : QI := ⟨((271997076019 : Rat) / 549755813888), ((543994152041 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G009082P07LogValue_exact : logI q11EdgeS001G009082P07LogArgument = q11EdgeS001G009082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082P07LogArgument q11EdgeS001G009082P07LogK q11EdgeS001G009082P07LogPositive q11EdgeS001G009082P07LogValue q11EdgeS001G009082P07LogK_exact q11EdgeS001G009082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P07LogArgument = N3.frac (642515763100841998624895592680187311170169) (391753004799045661848616385623291969140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391753004799045661848616385623291969140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391753004799045661848616385623291969140624 rfl
  have hInt7 : (0 : Int) * 391753004799045661848616385623291969140625 < (642515763100841998624895592680187311170169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642515763100841998624895592680187311170168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P07LogPositive.lo = N3.frac (271997076019) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G009082P07LogPositive.hi = N3.frac (543994152041) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G009082P07LogValue.lo = N3.frac (271997076019) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G009082P07LogValue.hi = N3.frac (543994152041) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (271997076019 : Int) * 549755813888 = (271997076019 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G009082P07LogPositive.lo = q11EdgeS001G009082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (543994152041 : Int) * 1099511627776 = (543994152041 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G009082P07LogPositive.hi = q11EdgeS001G009082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082P07AtanMagnitude : Rat := ((799725084176527454987 : Rat) / 54364996456250000000)
def q11EdgeS001G009082P07AtanReduced : Rat := ((54364996456250000000 : Rat) / 799725084176527454987)
def q11EdgeS001G009082P07AtanRatio : Rat := ((54364996456250000000 : Rat) / 799725084176527454987)
def q11EdgeS001G009082P07AtanDown : Rat := ((4671522981 : Rat) / 68719476736)
def q11EdgeS001G009082P07AtanUp : Rat := ((74744367697 : Rat) / 1099511627776)
def q11EdgeS001G009082P07AtanIndex : Nat := 0
theorem q11EdgeS001G009082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082P07AtanArgument = q11EdgeS001G009082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082P07AtanArgument = N3.frac (799725084176527454987) (54364996456250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54364996456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54364996456249999999 rfl
  have hInt5 : (0 : Int) * 54364996456250000000 ≤ (799725084176527454987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799725084176527454987 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082P07AtanMagnitude = N3.frac (799725084176527454987) (54364996456250000000) := rfl
  have hInt8 : (54364996456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54364996456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799725084176527454987 : Int) * 54364996456250000000 = (799725084176527454987 : Int) * 54364996456250000000 := rfl
  have hBridge11 : q11EdgeS001G009082P07AtanArgument = q11EdgeS001G009082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082P07AtanMagnitude = q11EdgeS001G009082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G009082P07AtanMagnitude = N3.frac (799725084176527454987) (54364996456250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54364996456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54364996456249999999 rfl
  have hInt5 : (1 : Int) * 54364996456250000000 < (799725084176527454987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 745360087720277454986 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54364996456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (799725084176527454987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799725084176527454987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54364996456250000000 * (799725084176527454987 : Int) = (54364996456250000000 : Int) * 1 * (799725084176527454987 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082P07AtanMagnitude) = N3.frac (54364996456250000000) (799725084176527454987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082P07AtanReduced = N3.frac (54364996456250000000) (799725084176527454987) := rfl
  have hInt14 : (799725084176527454987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (799725084176527454987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54364996456250000000 : Int) * 799725084176527454987 = (54364996456250000000 : Int) * 799725084176527454987 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082P07AtanMagnitude) = q11EdgeS001G009082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082P07AtanIndex_exact : atIdx q11EdgeS001G009082P07AtanReduced = q11EdgeS001G009082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G009082P07AtanReduced = N3.frac (54364996456250000000) (799725084176527454987) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (799725084176527454987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799725084176527454986 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (54364996456250000000 : Int) * 8 < (1 : Int) * 799725084176527454987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364805112526527454986 rfl
  have hBridge13 : q11EdgeS001G009082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082P07AtanIndex]
theorem q11EdgeS001G009082P07AtanRatio_exact : (q11EdgeS001G009082P07AtanReduced - (q11EdgeS001G009082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082P07AtanReduced * ((q11EdgeS001G009082P07AtanIndex : Rat) / 4)) = q11EdgeS001G009082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G009082P07AtanReduced = N3.frac (54364996456250000000) (799725084176527454987) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (799725084176527454987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799725084176527454987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54364996456250000000 : Int) * 1 - (0 : Int) * 799725084176527454987) * (799725084176527454987 : Int) = (54364996456250000000 : Int) * 799725084176527454987 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082P07AtanReduced - ((q11EdgeS001G009082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (54364996456250000000) (799725084176527454987) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (799725084176527454987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54364996456250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 799725084176527454987 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082P07AtanReduced * ((q11EdgeS001G009082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082P07AtanReduced * ((q11EdgeS001G009082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (799725084176527454987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (799725084176527454987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54364996456250000000 : Int) * 1 * (799725084176527454987 : Int) = (54364996456250000000 : Int) * 799725084176527454987 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P07AtanReduced - ((q11EdgeS001G009082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P07AtanReduced * ((q11EdgeS001G009082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54364996456250000000) (799725084176527454987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082P07AtanRatio = N3.frac (54364996456250000000) (799725084176527454987) := rfl
  have hInt35 : (799725084176527454987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (799725084176527454987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54364996456250000000 : Int) * 799725084176527454987 = (54364996456250000000 : Int) * 799725084176527454987 := rfl
  have hBridge38 : ((q11EdgeS001G009082P07AtanReduced - ((q11EdgeS001G009082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P07AtanReduced * ((q11EdgeS001G009082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082P07AtanDown_exact : rdn q11EdgeS001G009082P07AtanRatio = q11EdgeS001G009082P07AtanDown := by
  have hBridge1 : q11EdgeS001G009082P07AtanRatio = N3.frac (54364996456250000000) (799725084176527454987) := rfl
  have hInt2 : 0 < (799725084176527454987 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74744367696 : Int) * 799725084176527454987 ≤ (54364996456250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242989600812583100048 rfl
  have hInt4 : (54364996456250000000 : Int) * 1099511627776 < ((74744367696 : Int)+1) * 799725084176527454987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556735483363944354938 rfl
  have hBridge5 : (rdn q11EdgeS001G009082P07AtanRatio) = N3.frac (74744367696) 1099511627776 := root129_rdn_cert (74744367696 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74744367696 : Int) * 68719476736 = (4671522981 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082P07AtanRatio) = q11EdgeS001G009082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082P07AtanUp_exact : rup q11EdgeS001G009082P07AtanRatio = q11EdgeS001G009082P07AtanUp := by
  have hBridge1 : q11EdgeS001G009082P07AtanRatio = N3.frac (54364996456250000000) (799725084176527454987) := rfl
  have hInt2 : 0 < (799725084176527454987 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74744367697 : Int)-1) * 799725084176527454987 < (54364996456250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242989600812583100047 rfl
  have hInt4 : (54364996456250000000 : Int) * 1099511627776 ≤ (74744367697 : Int) * 799725084176527454987 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556735483363944354939 rfl
  have hBridge5 : (rup q11EdgeS001G009082P07AtanRatio) = N3.frac (74744367697) 1099511627776 := root129_rup_cert (74744367697 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P07AtanUp = N3.frac (74744367697) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74744367697 : Int) * 1099511627776 = (74744367697 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082P07AtanRatio) = q11EdgeS001G009082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082P07AtanH0 : Rat := ((902799922913455916151457388211127032778069728049884411724320188916584118389239905027117740647539946682262593077 : Rat) / (385 * 2 ^ 360))
def q11EdgeS001G009082P07AtanH1 : Rat := ((190940297907959597531390339305657352430387817417985416737819314910591978235065229793972809 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS001G009082P07AtanH2 : Rat := ((8082375343206325798008222109304371933316891046954529799824659076997 : Rat) / (385 * 2 ^ 216))
def q11EdgeS001G009082P07AtanH3 : Rat := ((244429822719774723173168434240517951952200855 : Rat) / (77 * 2 ^ 144))
def q11EdgeS001G009082P07AtanH4 : Rat := ((51749623168907997213407 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G009082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P07AtanP1 : Rat := ((21823126962011126361 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G009082P07AtanP2 : Rat := ((476248870400056973421456214359909102321 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G009082P07AtanP3 : Rat := ((10393239564254825979867811749207038429717293611401609383881 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G009082P07AtanP4 : Rat := ((226812986557330263215222693669904690481535331221958720092229107321508047587041 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G009082P07AtanP5 : Rat := ((4949768602273541229078608178766721367203022224367418576825166242516037970139500330501300597087801 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G009082P07AtanP6 : Rat := ((108019428639991845007859353403940865268924287909195740123812288682907841977066327550516323337410265465803276422622161 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G009082P07AtanH6_exact : hsum (-q11EdgeS001G009082P07AtanDown ^ 2) 6 0 = q11EdgeS001G009082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge8 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (-21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082P07AtanH5_exact : hsum (-q11EdgeS001G009082P07AtanDown ^ 2) 5 1 = q11EdgeS001G009082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge8 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (-21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21823126962011126361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH6)) = q11EdgeS001G009082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P07AtanDown ^ 2) 5 0 q11EdgeS001G009082P07AtanH6 q11EdgeS001G009082P07AtanH5 q11EdgeS001G009082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b6ce94ebe8732304 : q11EdgeS001G009082P07AtanH4 = N3.frac (51749623168907997213407) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanH4_exact : hsum (-q11EdgeS001G009082P07AtanDown ^ 2) 4 2 = q11EdgeS001G009082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge8 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (-21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P07AtanH4 = N3.frac (51749623168907997213407) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_b6ce94ebe8732304
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21823126962011126361 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-21823126962011126361 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH5) = N3.frac (-21823126962011126361) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-21823126962011126361 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51749623168907997213407 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH5)) = N3.frac (51749623168907997213407) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51749623168907997213407 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51749623168907997213407 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH5)) = q11EdgeS001G009082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P07AtanDown ^ 2) 4 1 q11EdgeS001G009082P07AtanH5 q11EdgeS001G009082P07AtanH4 q11EdgeS001G009082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_62d421c06ad21076 : q11EdgeS001G009082P07AtanH3 = N3.frac (244429822719774723173168434240517951952200855) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanH3_exact : hsum (-q11EdgeS001G009082P07AtanDown ^ 2) 3 3 = q11EdgeS001G009082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge8 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (-21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P07AtanH3 = N3.frac (244429822719774723173168434240517951952200855) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_62d421c06ad21076
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P07AtanH4 = N3.frac (51749623168907997213407) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_b6ce94ebe8732304
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21823126962011126361 : Int) * (51749623168907997213407 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-125482066294590197674923822659146373369103 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH4) = N3.frac (-125482066294590197674923822659146373369103) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-125482066294590197674923822659146373369103 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (244429822719774723173168434240517951952200855 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH4)) = N3.frac (244429822719774723173168434240517951952200855) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (244429822719774723173168434240517951952200855 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (244429822719774723173168434240517951952200855 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH4)) = q11EdgeS001G009082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P07AtanDown ^ 2) 3 2 q11EdgeS001G009082P07AtanH4 q11EdgeS001G009082P07AtanH3 q11EdgeS001G009082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b5879af795b8230d : q11EdgeS001G009082P07AtanH2 = N3.frac (8082375343206325798008222109304371933316891046954529799824659076997) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanH2_exact : hsum (-q11EdgeS001G009082P07AtanDown ^ 2) 2 4 = q11EdgeS001G009082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge8 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (-21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P07AtanH2 = N3.frac (8082375343206325798008222109304371933316891046954529799824659076997) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b5879af795b8230d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P07AtanH3 = N3.frac (244429822719774723173168434240517951952200855) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_62d421c06ad21076
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-21823126962011126361 : Int) * (244429822719774723173168434240517951952200855 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-5334223054515515546293204467650271047606259777550353351457238655 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH3) = N3.frac (-5334223054515515546293204467650271047606259777550353351457238655) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-5334223054515515546293204467650271047606259777550353351457238655 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8082375343206325798008222109304371933316891046954529799824659076997 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH3)) = N3.frac (8082375343206325798008222109304371933316891046954529799824659076997) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8082375343206325798008222109304371933316891046954529799824659076997 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8082375343206325798008222109304371933316891046954529799824659076997 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH3)) = q11EdgeS001G009082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P07AtanDown ^ 2) 2 3 q11EdgeS001G009082P07AtanH3 q11EdgeS001G009082P07AtanH2 q11EdgeS001G009082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4d2474d05452917c : q11EdgeS001G009082P07AtanH1 = N3.frac (190940297907959597531390339305657352430387817417985416737819314910591978235065229793972809) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanH1_exact : hsum (-q11EdgeS001G009082P07AtanDown ^ 2) 1 5 = q11EdgeS001G009082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge8 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (-21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P07AtanH1 = N3.frac (190940297907959597531390339305657352430387817417985416737819314910591978235065229793972809) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4d2474d05452917c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P07AtanH2 = N3.frac (8082375343206325798008222109304371933316891046954529799824659076997) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b5879af795b8230d
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-21823126962011126361 : Int) * (8082375343206325798008222109304371933316891046954529799824659076997 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-176382703269419899477275410289557002762600212997818158919772064424809371586706595417917 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH2) = N3.frac (-176382703269419899477275410289557002762600212997818158919772064424809371586706595417917) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-176382703269419899477275410289557002762600212997818158919772064424809371586706595417917 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (190940297907959597531390339305657352430387817417985416737819314910591978235065229793972809 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH2)) = N3.frac (190940297907959597531390339305657352430387817417985416737819314910591978235065229793972809) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (190940297907959597531390339305657352430387817417985416737819314910591978235065229793972809 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (190940297907959597531390339305657352430387817417985416737819314910591978235065229793972809 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH2)) = q11EdgeS001G009082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P07AtanDown ^ 2) 1 4 q11EdgeS001G009082P07AtanH2 q11EdgeS001G009082P07AtanH1 q11EdgeS001G009082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9754eb1c4086380b : q11EdgeS001G009082P07AtanH0 = N3.frac (902799922913455916151457388211127032778069728049884411724320188916584118389239905027117740647539946682262593077) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanH0_exact : hsum (-q11EdgeS001G009082P07AtanDown ^ 2) 0 6 = q11EdgeS001G009082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge8 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (-21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P07AtanH0 = N3.frac (902799922913455916151457388211127032778069728049884411724320188916584118389239905027117740647539946682262593077) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_9754eb1c4086380b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P07AtanH1 = N3.frac (190940297907959597531390339305657352430387817417985416737819314910591978235065229793972809) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4d2474d05452917c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-21823126962011126361 : Int) * (190940297907959597531390339305657352430387817417985416737819314910591978235065229793972809 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-1388971454469876585992641552767722761568053279818738497986835123316356279884345706406373730596003985032372683 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH1) = N3.frac (-1388971454469876585992641552767722761568053279818738497986835123316356279884345706406373730596003985032372683) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-1388971454469876585992641552767722761568053279818738497986835123316356279884345706406373730596003985032372683 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (902799922913455916151457388211127032778069728049884411724320188916584118389239905027117740647539946682262593077 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH1)) = N3.frac (902799922913455916151457388211127032778069728049884411724320188916584118389239905027117740647539946682262593077) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (902799922913455916151457388211127032778069728049884411724320188916584118389239905027117740647539946682262593077 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (902799922913455916151457388211127032778069728049884411724320188916584118389239905027117740647539946682262593077 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P07AtanDown ^ 2)) * q11EdgeS001G009082P07AtanH1)) = q11EdgeS001G009082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P07AtanDown ^ 2) 0 5 q11EdgeS001G009082P07AtanH1 q11EdgeS001G009082P07AtanH0 q11EdgeS001G009082P07AtanH1_exact hBridge33
theorem q11EdgeS001G009082P07AtanP0_exact : (q11EdgeS001G009082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G009082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1c38e4204ac32221 : q11EdgeS001G009082P07AtanP1 = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanP1_exact : (q11EdgeS001G009082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G009082P07AtanP1 = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1c38e4204ac32221
  have hBridge2 : q11EdgeS001G009082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge10 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21823126962011126361 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P07AtanP0 * (q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21823126962011126361 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (21823126962011126361 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P07AtanP0 * (q11EdgeS001G009082P07AtanDown ^ 2)) = q11EdgeS001G009082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P07AtanDown ^ 2) 0 q11EdgeS001G009082P07AtanP0 q11EdgeS001G009082P07AtanP1 q11EdgeS001G009082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c2ba77d27dc58e4f : q11EdgeS001G009082P07AtanP2 = N3.frac (476248870400056973421456214359909102321) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanP2_exact : (q11EdgeS001G009082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G009082P07AtanP2 = N3.frac (476248870400056973421456214359909102321) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_c2ba77d27dc58e4f
  have hBridge2 : q11EdgeS001G009082P07AtanP1 = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1c38e4204ac32221
  have hBridge3 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge10 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21823126962011126361 : Int) * (21823126962011126361 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (476248870400056973421456214359909102321 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P07AtanP1 * (q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (476248870400056973421456214359909102321) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476248870400056973421456214359909102321 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (476248870400056973421456214359909102321 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P07AtanP1 * (q11EdgeS001G009082P07AtanDown ^ 2)) = q11EdgeS001G009082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P07AtanDown ^ 2) 1 q11EdgeS001G009082P07AtanP1 q11EdgeS001G009082P07AtanP2 q11EdgeS001G009082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6c9a798f689ee236 : q11EdgeS001G009082P07AtanP3 = N3.frac (10393239564254825979867811749207038429717293611401609383881) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanP3_exact : (q11EdgeS001G009082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G009082P07AtanP3 = N3.frac (10393239564254825979867811749207038429717293611401609383881) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_6c9a798f689ee236
  have hBridge2 : q11EdgeS001G009082P07AtanP2 = N3.frac (476248870400056973421456214359909102321) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_c2ba77d27dc58e4f
  have hBridge3 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge10 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (476248870400056973421456214359909102321 : Int) * (21823126962011126361 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (10393239564254825979867811749207038429717293611401609383881 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P07AtanP2 * (q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (10393239564254825979867811749207038429717293611401609383881) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10393239564254825979867811749207038429717293611401609383881 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (10393239564254825979867811749207038429717293611401609383881 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P07AtanP2 * (q11EdgeS001G009082P07AtanDown ^ 2)) = q11EdgeS001G009082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P07AtanDown ^ 2) 2 q11EdgeS001G009082P07AtanP2 q11EdgeS001G009082P07AtanP3 q11EdgeS001G009082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b3d83f791da394fd : q11EdgeS001G009082P07AtanP4 = N3.frac (226812986557330263215222693669904690481535331221958720092229107321508047587041) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanP4_exact : (q11EdgeS001G009082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G009082P07AtanP4 = N3.frac (226812986557330263215222693669904690481535331221958720092229107321508047587041) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b3d83f791da394fd
  have hBridge2 : q11EdgeS001G009082P07AtanP3 = N3.frac (10393239564254825979867811749207038429717293611401609383881) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_6c9a798f689ee236
  have hBridge3 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge10 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10393239564254825979867811749207038429717293611401609383881 : Int) * (21823126962011126361 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (226812986557330263215222693669904690481535331221958720092229107321508047587041 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P07AtanP3 * (q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (226812986557330263215222693669904690481535331221958720092229107321508047587041) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226812986557330263215222693669904690481535331221958720092229107321508047587041 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (226812986557330263215222693669904690481535331221958720092229107321508047587041 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P07AtanP3 * (q11EdgeS001G009082P07AtanDown ^ 2)) = q11EdgeS001G009082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P07AtanDown ^ 2) 3 q11EdgeS001G009082P07AtanP3 q11EdgeS001G009082P07AtanP4 q11EdgeS001G009082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_89eae9ba3a3a468d : q11EdgeS001G009082P07AtanP5 = N3.frac (4949768602273541229078608178766721367203022224367418576825166242516037970139500330501300597087801) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanP5_exact : (q11EdgeS001G009082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G009082P07AtanP5 = N3.frac (4949768602273541229078608178766721367203022224367418576825166242516037970139500330501300597087801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_89eae9ba3a3a468d
  have hBridge2 : q11EdgeS001G009082P07AtanP4 = N3.frac (226812986557330263215222693669904690481535331221958720092229107321508047587041) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b3d83f791da394fd
  have hBridge3 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge10 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226812986557330263215222693669904690481535331221958720092229107321508047587041 : Int) * (21823126962011126361 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (4949768602273541229078608178766721367203022224367418576825166242516037970139500330501300597087801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P07AtanP4 * (q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (4949768602273541229078608178766721367203022224367418576825166242516037970139500330501300597087801) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4949768602273541229078608178766721367203022224367418576825166242516037970139500330501300597087801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (4949768602273541229078608178766721367203022224367418576825166242516037970139500330501300597087801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P07AtanP4 * (q11EdgeS001G009082P07AtanDown ^ 2)) = q11EdgeS001G009082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P07AtanDown ^ 2) 4 q11EdgeS001G009082P07AtanP4 q11EdgeS001G009082P07AtanP5 q11EdgeS001G009082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2860abcfdfae5b0c : q11EdgeS001G009082P07AtanP6 = N3.frac (108019428639991845007859353403940865268924287909195740123812288682907841977066327550516323337410265465803276422622161) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanP6_exact : (q11EdgeS001G009082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G009082P07AtanP6 = N3.frac (108019428639991845007859353403940865268924287909195740123812288682907841977066327550516323337410265465803276422622161) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_2860abcfdfae5b0c
  have hBridge2 : q11EdgeS001G009082P07AtanP5 = N3.frac (4949768602273541229078608178766721367203022224367418576825166242516037970139500330501300597087801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_89eae9ba3a3a468d
  have hBridge3 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4671522981 : Int) * (4671522981 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (21823126962011126361 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P07AtanDown ^ 2) = (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanDown) := pow_two q11EdgeS001G009082P07AtanDown
  have hBridge10 : (q11EdgeS001G009082P07AtanDown ^ 2) = N3.frac (21823126962011126361) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4949768602273541229078608178766721367203022224367418576825166242516037970139500330501300597087801 : Int) * (21823126962011126361 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (108019428639991845007859353403940865268924287909195740123812288682907841977066327550516323337410265465803276422622161 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P07AtanP5 * (q11EdgeS001G009082P07AtanDown ^ 2)) = N3.frac (108019428639991845007859353403940865268924287909195740123812288682907841977066327550516323337410265465803276422622161) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108019428639991845007859353403940865268924287909195740123812288682907841977066327550516323337410265465803276422622161 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (108019428639991845007859353403940865268924287909195740123812288682907841977066327550516323337410265465803276422622161 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P07AtanP5 * (q11EdgeS001G009082P07AtanDown ^ 2)) = q11EdgeS001G009082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P07AtanDown ^ 2) 5 q11EdgeS001G009082P07AtanP5 q11EdgeS001G009082P07AtanP6 q11EdgeS001G009082P07AtanP5_exact hBridge19
def q11EdgeS001G009082P07AtanSeries : QI := ⟨((258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491 : Rat) / (5005 * 2 ^ 468)), ((258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS001G009082P07AtanShifted : QI := ⟨((258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491 : Rat) / (5005 * 2 ^ 468)), ((258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS001G009082P07AtanPositive : QI := ⟨((109347367077250504527705571262156151386204816929056069563859940852698575019326344695463130275913470598288897864014883778778089938804280847436932708133951040863 : Rat) / (95462799072265625 * 2 ^ 468)), ((109347367077316683641619654641350710865283491746835729984115557167777158371391876564232366465216058369865629963745997781646449104327058684770373876163623457441 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS001G009082P07AtanValue : QI := ⟨((1652479277181 : Rat) / 1099511627776), ((1652479277183 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_86a0082586c3f34f : q11EdgeS001G009082P07AtanSeries.lo = N3.frac (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ee79de3d0229f7b : q11EdgeS001G009082P07AtanSeries.hi = N3.frac (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanSeries_exact : atser q11EdgeS001G009082P07AtanRatio = q11EdgeS001G009082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082P07AtanRatio q11EdgeS001G009082P07AtanDown q11EdgeS001G009082P07AtanUp q11EdgeS001G009082P07AtanH0 q11EdgeS001G009082P07AtanP6 q11EdgeS001G009082P07AtanSeries
    q11EdgeS001G009082P07AtanDown_exact q11EdgeS001G009082P07AtanUp_exact q11EdgeS001G009082P07AtanH0_exact q11EdgeS001G009082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P07AtanDown = N3.frac (4671522981) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G009082P07AtanUp = N3.frac (74744367697) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082P07AtanH0 = N3.frac (902799922913455916151457388211127032778069728049884411724320188916584118389239905027117740647539946682262593077) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_9754eb1c4086380b
  have hBridge7 : q11EdgeS001G009082P07AtanP6 = N3.frac (108019428639991845007859353403940865268924287909195740123812288682907841977066327550516323337410265465803276422622161) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_2860abcfdfae5b0c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (4671522981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4671522981 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4671522981 : Int) * (902799922913455916151457388211127032778069728049884411724320188916584118389239905027117740647539946682262593077 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (4217450587135237786431942265670518413533093007405455343763827599126084201074958919456437953627780682041704408635857002537 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanH0) = N3.frac (4217450587135237786431942265670518413533093007405455343763827599126084201074958919456437953627780682041704408635857002537) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4671522981 : Int) * (108019428639991845007859353403940865268924287909195740123812288682907841977066327550516323337410265465803276422622161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (504615243286211479606805095042310328068804556116868341215692891912410205700981824113510442886338672148810675433374893391381941 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanP6) = N3.frac (504615243286211479606805095042310328068804556116868341215692891912410205700981824113510442886338672148810675433374893391381941) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (504615243286211479606805095042310328068804556116868341215692891912410205700981824113510442886338672148810675433374893391381941 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (504615243286211479606805095042310328068804556116868341215692891912410205700981824113510442886338672148810675433374893391381941 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanP6) / (13 : Rat)) = N3.frac (504615243286211479606805095042310328068804556116868341215692891912410205700981824113510442886338672148810675433374893391381941) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((4217450587135237786431942265670518413533093007405455343763827599126084201074958919456437953627780682041704408635857002537 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (504615243286211479606805095042310328068804556116868341215692891912410205700981824113510442886338672148810675433374893391381941 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanH0) - ((q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanP6) / (13 : Rat))) = N3.frac (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((4217450587135237786431942265670518413533093007405455343763827599126084201074958919456437953627780682041704408635857002537 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (504615243286211479606805095042310328068804556116868341215692891912410205700981824113510442886338672148810675433374893391381941 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (258912514846002783807887765007754334704045849372990772149457725108393377755782912630503245216747305133984237677598531750162910012827991610955061 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanH0) + ((q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanP6) / (13 : Rat))) = N3.frac (258912514846002783807887765007754334704045849372990772149457725108393377755782912630503245216747305133984237677598531750162910012827991610955061) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((74744367697 : Int) * 68719476736 - (4671522981 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G009082P07AtanUp - q11EdgeS001G009082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((258912514846002783807887765007754334704045849372990772149457725108393377755782912630503245216747305133984237677598531750162910012827991610955061 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanH0) + ((q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P07AtanUp - q11EdgeS001G009082P07AtanDown)) = N3.frac (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082P07AtanSeries.lo = N3.frac (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_86a0082586c3f34f
  have hBridge52 : q11EdgeS001G009082P07AtanSeries.hi = N3.frac (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2ee79de3d0229f7b
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanH0) - ((q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanP6) / (13 : Rat))) = q11EdgeS001G009082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanH0) + ((q11EdgeS001G009082P07AtanDown * q11EdgeS001G009082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P07AtanUp - q11EdgeS001G009082P07AtanDown)) = q11EdgeS001G009082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_654e4daf781f5054 : q11EdgeS001G009082P07AtanShifted.lo = N3.frac (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ada2751a963a6dcf : q11EdgeS001G009082P07AtanShifted.hi = N3.frac (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanShifted_exact : atanS q11EdgeS001G009082P07AtanReduced = q11EdgeS001G009082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082P07AtanReduced q11EdgeS001G009082P07AtanRatio q11EdgeS001G009082P07AtanIndex q11EdgeS001G009082P07AtanSeries q11EdgeS001G009082P07AtanShifted
    q11EdgeS001G009082P07AtanIndex_exact q11EdgeS001G009082P07AtanRatio_exact q11EdgeS001G009082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P07AtanSeries.lo = N3.frac (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_86a0082586c3f34f
  have hBridge5 : q11EdgeS001G009082P07AtanSeries.hi = N3.frac (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2ee79de3d0229f7b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082P07AtanSeries.lo) = N3.frac (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082P07AtanSeries.hi) = N3.frac (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082P07AtanShifted.lo = N3.frac (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_654e4daf781f5054
  have hBridge17 : q11EdgeS001G009082P07AtanShifted.hi = N3.frac (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ada2751a963a6dcf
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082P07AtanSeries.lo) = q11EdgeS001G009082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082P07AtanSeries.hi) = q11EdgeS001G009082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d2039e6a6a4d9333 : q11EdgeS001G009082P07AtanPositive.lo = N3.frac (109347367077250504527705571262156151386204816929056069563859940852698575019326344695463130275913470598288897864014883778778089938804280847436932708133951040863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4db9a5df836f0098 : q11EdgeS001G009082P07AtanPositive.hi = N3.frac (109347367077316683641619654641350710865283491746835729984115557167777158371391876564232366465216058369865629963745997781646449104327058684770373876163623457441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G009082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P07AtanPositive_exact : atanP q11EdgeS001G009082P07AtanMagnitude = q11EdgeS001G009082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082P07AtanMagnitude q11EdgeS001G009082P07AtanReduced q11EdgeS001G009082P07AtanShifted q11EdgeS001G009082P07AtanPositive
    q11EdgeS001G009082P07AtanReduced_exact q11EdgeS001G009082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P07AtanMagnitude = N3.frac (799725084176527454987) (54364996456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54364996456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54364996456249999999 rfl
  have hInt7 : (1 : Int) * 54364996456250000000 < (799725084176527454987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 745360087720277454986 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082P07AtanShifted.lo = N3.frac (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_654e4daf781f5054
  have hBridge24 : q11EdgeS001G009082P07AtanShifted.hi = N3.frac (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ada2751a963a6dcf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (258912514849472086762656434600801825451954882856915614040021715598075440331026957541895034277576073109622042324692892502878366232078995525932341 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (109347367077250504527705571262156151386204816929056069563859940852698575019326344695463130275913470598288897864014883778778089938804280847436932708133951040863 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P07AtanShifted.hi) = N3.frac (109347367077250504527705571262156151386204816929056069563859940852698575019326344695463130275913470598288897864014883778778089938804280847436932708133951040863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (258912514846002395254150434624915037464122666794038159169949515119770641672256140074644855460742737730943215196820977165942826314160080246860491 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (109347367077316683641619654641350710865283491746835729984115557167777158371391876564232366465216058369865629963745997781646449104327058684770373876163623457441 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P07AtanShifted.lo) = N3.frac (109347367077316683641619654641350710865283491746835729984115557167777158371391876564232366465216058369865629963745997781646449104327058684770373876163623457441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082P07AtanPositive.lo = N3.frac (109347367077250504527705571262156151386204816929056069563859940852698575019326344695463130275913470598288897864014883778778089938804280847436932708133951040863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d2039e6a6a4d9333
  have hBridge46 : q11EdgeS001G009082P07AtanPositive.hi = N3.frac (109347367077316683641619654641350710865283491746835729984115557167777158371391876564232366465216058369865629963745997781646449104327058684770373876163623457441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4db9a5df836f0098
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (109347367077250504527705571262156151386204816929056069563859940852698575019326344695463130275913470598288897864014883778778089938804280847436932708133951040863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (109347367077250504527705571262156151386204816929056069563859940852698575019326344695463130275913470598288897864014883778778089938804280847436932708133951040863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P07AtanShifted.hi) = q11EdgeS001G009082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (109347367077316683641619654641350710865283491746835729984115557167777158371391876564232366465216058369865629963745997781646449104327058684770373876163623457441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (109347367077316683641619654641350710865283491746835729984115557167777158371391876564232366465216058369865629963745997781646449104327058684770373876163623457441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P07AtanShifted.lo) = q11EdgeS001G009082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082P07AtanValue_exact : atanI q11EdgeS001G009082P07AtanArgument = q11EdgeS001G009082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082P07AtanArgument q11EdgeS001G009082P07AtanMagnitude q11EdgeS001G009082P07AtanPositive q11EdgeS001G009082P07AtanValue
    q11EdgeS001G009082P07AtanMagnitude_exact q11EdgeS001G009082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P07AtanArgument = N3.frac (799725084176527454987) (54364996456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54364996456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54364996456249999999 rfl
  have hInt7 : (0 : Int) * 54364996456250000000 ≤ (799725084176527454987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799725084176527454987 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P07AtanPositive.lo = N3.frac (109347367077250504527705571262156151386204816929056069563859940852698575019326344695463130275913470598288897864014883778778089938804280847436932708133951040863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d2039e6a6a4d9333
  have hBridge10 : q11EdgeS001G009082P07AtanPositive.hi = N3.frac (109347367077316683641619654641350710865283491746835729984115557167777158371391876564232366465216058369865629963745997781646449104327058684770373876163623457441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4db9a5df836f0098
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1652479277181 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (109347367077250504527705571262156151386204816929056069563859940852698575019326344695463130275913470598288897864014883778778089938804280847436932708133951040863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35915523120985181600144501309045642335666330831202584100282881736227544529675630245935875157328811196339716227086997852259253100819829347336424389566621810688 rfl
  have hInt13 : (109347367077250504527705571262156151386204816929056069563859940852698575019326344695463130275913470598288897864014883778778089938804280847436932708133951040863 : Int) * 1099511627776 < ((1652479277181 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36841033181005068143842811860543611553133169373597953733894287201754448210475501879015849019118921716292612185700246558887560522204497718263575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS001G009082P07AtanPositive.lo) = N3.frac (1652479277181) 1099511627776 := root129_rdn_cert (1652479277181 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1652479277183 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (109347367077316683641619654641350710865283491746835729984115557167777158371391876564232366465216058369865629963745997781646449104327058684770373876163623457441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35923672083442078725353932784500754112761445406174982864261787583912988643190598333279709916326255345734917021916472571270917409504344221572273809290969481215 rfl
  have hInt17 : (109347367077316683641619654641350710865283491746835729984115557167777158371391876564232366465216058369865629963745997781646449104327058684770373876163623457441 : Int) * 1099511627776 ≤ (1652479277183 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36832884218548171018633380385088499776038054798625554969915381354069004096960533791672014260121477566897411390870771839875896213519982844027726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS001G009082P07AtanPositive.hi) = N3.frac (1652479277183) 1099511627776 := root129_rup_cert (1652479277183 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082P07AtanValue.lo = N3.frac (1652479277181) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G009082P07AtanValue.hi = N3.frac (1652479277183) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1652479277181 : Int) * 1099511627776 = (1652479277181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082P07AtanPositive.lo) = q11EdgeS001G009082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1652479277183 : Int) * 1099511627776 = (1652479277183 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082P07AtanPositive.hi) = q11EdgeS001G009082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082P07 : EV := ⟨⟨((-913796952137 : Rat) / 1099511627776), ((-456898476067 : Rat) / 549755813888)⟩, ⟨((271997076019 : Rat) / 1099511627776), ((543994152041 : Rat) / 2199023255552)⟩, ⟨((1652479277181 : Rat) / 1099511627776), ((1652479277183 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G009082P07AtU_exact : edge q11EdgeS001G009082P07U q11EdgeS001G009082Y = q11EdgeS001G009082P07 := by
  refine q11Edge082_exact q11EdgeS001G009082P07U q11EdgeS001G009082Y q11EdgeS001G009082P07LogArgument q11EdgeS001G009082P07AtanArgument q11EdgeS001G009082P07LogValue q11EdgeS001G009082P07AtanValue q11EdgeS001G009082P07
    q11EdgeS001G009082P07LogArgument_exact q11EdgeS001G009082P07AtanArgument_exact q11EdgeS001G009082P07LogValue_exact q11EdgeS001G009082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P07U = N3.frac (799725084176527454987) (625901753312007955625) := rfl
  have hBridge5 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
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
  have hInt17 : 0 < (625901753312007955625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625901753312007955624 rfl
  have hInt18 : (0 : Int) * 625901753312007955625 ≤ (799725084176527454987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799725084176527454987 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082P07LogValue.lo = N3.frac (271997076019) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G009082P07LogValue.hi = N3.frac (543994152041) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (271997076019 : Int) * (1099511627776 : Int) = (271997076019 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.lo) = N3.frac (271997076019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (543994152041 : Int) * (2199023255552 : Int) = (543994152041 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.hi) = N3.frac (543994152041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082P07AtanValue.lo = N3.frac (1652479277181) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G009082P07AtanValue.hi = N3.frac (1652479277183) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((271997076019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827514551757 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.lo) - (1 : Rat)) = N3.frac (-827514551757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625901753312007955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688186255611938266496305725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (799725084176527454987 : Int) * (-827514551757 : Int) * (688186255611938266496305725440000 : Int) = (-661784144561168210374371299262159 : Int) * 625901753312007955625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.lo) - (1 : Rat))) = N3.frac (-661784144561168210374371299262159) (688186255611938266496305725440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (1652479277181 : Int) * (8602328195149228331203821568 : Int) = (1122962875599645331122890625 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082P07AtanValue.lo) = N3.frac (1122962875599645331122890625) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688186255611938266496305725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688186255611938266496305725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-661784144561168210374371299262159 : Int) * 8602328195149228331203821568 + (1122962875599645331122890625 : Int) * 688186255611938266496305725440000) * (688186255611938266496305725440000 : Int) = (-571947114513196583884540049262159 : Int) * 688186255611938266496305725440000 * 8602328195149228331203821568 := rfl
  have hBridge57 : ((q11EdgeS001G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P07AtanValue.lo)) = N3.frac (-571947114513196583884540049262159) (688186255611938266496305725440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((543994152041 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655029103511 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1655029103511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625901753312007955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (799725084176527454987 : Int) * (-1655029103511 : Int) * (1376372511223876532992611450880000 : Int) = (-1323568289119937245496213016159357 : Int) * 625901753312007955625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1323568289119937245496213016159357) (1376372511223876532992611450880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (1652479277183 : Int) * (8602328195149228331203821568 : Int) = (1122962875601004456034296875 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082P07AtanValue.hi) = N3.frac (1122962875601004456034296875) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1323568289119937245496213016159357 : Int) * 8602328195149228331203821568 + (1122962875601004456034296875 : Int) * 1376372511223876532992611450880000) * (1376372511223876532992611450880000 : Int) = (-1143894229023776532530725516159357 : Int) * 1376372511223876532992611450880000 * 8602328195149228331203821568 := rfl
  have hBridge77 : ((q11EdgeS001G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P07AtanValue.hi)) = N3.frac (-1143894229023776532530725516159357) (1376372511223876532992611450880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688186255611938266496305725440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-913796952137 : Int) * 688186255611938266496305725440000 ≤ (-571947114513196583884540049262159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572549975350274871915073415151616 rfl
  have hInt80 : (-571947114513196583884540049262159 : Int) * 1099511627776 < ((-913796952137 : Int)+1) * 688186255611938266496305725440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115636280261663394581232310288383 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P07AtanValue.lo))) = N3.frac (-913796952137) 1099511627776 := root129_rdn_cert (-913796952137 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376372511223876532992611450880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-913796952134 : Int)-1) * 1376372511223876532992611450880000 < (-1143894229023776532530725516159357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269375798472085281811856745299967 rfl
  have hInt84 : (-1143894229023776532530725516159357 : Int) * 1099511627776 ≤ (-913796952134 : Int) * 1376372511223876532992611450880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106996712751791251180754705580032 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P07AtanValue.hi))) = N3.frac (-913796952134) 1099511627776 := root129_rup_cert (-913796952134 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082P07.g.lo = N3.frac (-913796952137) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-913796952137 : Int) * 1099511627776 = (-913796952137 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P07AtanValue.lo))) = q11EdgeS001G009082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082P07.g.hi = N3.frac (-456898476067) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-913796952134 : Int) * 549755813888 = (-456898476067 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P07AtanValue.hi))) = q11EdgeS001G009082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082P07.l.lo = N3.frac (271997076019) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (271997076019 : Int) * 1099511627776 = (271997076019 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.lo) = q11EdgeS001G009082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082P07.l.hi = N3.frac (543994152041) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (543994152041 : Int) * 2199023255552 = (543994152041 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P07LogValue.hi) = q11EdgeS001G009082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082P07.a.lo = N3.frac (1652479277181) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1652479277181 : Int) * 1099511627776 = (1652479277181 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G009082P07AtanValue.lo = q11EdgeS001G009082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082P07.a.hi = N3.frac (1652479277183) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1652479277183 : Int) * 1099511627776 = (1652479277183 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G009082P07AtanValue.hi = q11EdgeS001G009082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082P07_exact : edge (q11EdgeS001G009082X - pinnedEdge 7) q11EdgeS001G009082Y = q11EdgeS001G009082P07 := by
  rw [q11EdgeS001G009082P07U_exact]
  exact q11EdgeS001G009082P07AtU_exact

end Li2Lean.P0.Q11Data
end
