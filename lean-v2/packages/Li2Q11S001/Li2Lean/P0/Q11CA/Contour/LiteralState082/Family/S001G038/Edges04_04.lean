/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G038.Coordinates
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
def q11EdgeS001G038082P04U : Rat := ((2066410985507312874691 : Rat) / 1254542340027424045000)
def q11EdgeS001G038082P04LogArgument : Rat := ((4299829967697572062424813114097246268345481 : Rat) / 1573876482921484851173882678244162025000000)
def q11EdgeS001G038082P04AtanArgument : Rat := ((2066410985507312874691 : Rat) / 172556097175000000000)
theorem q11EdgeS001G038082P04U_exact : q11EdgeS001G038082X - pinnedEdge 4 = q11EdgeS001G038082P04U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 32 - (24 : Int) * 1254542340027424045000) * (1254542340027424045000 : Int) = (2066410985507312874691 : Int) * 1254542340027424045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G038082X - pinnedEdge 4) = N3.frac (2066410985507312874691) (1254542340027424045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082P04U = N3.frac (2066410985507312874691) (1254542340027424045000) := rfl
  have hInt9 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2066410985507312874691 : Int) * 1254542340027424045000 = (2066410985507312874691 : Int) * 1254542340027424045000 := rfl
  have hBridge12 : (q11EdgeS001G038082X - pinnedEdge 4) = q11EdgeS001G038082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082P04LogArgument_exact : q11EdgeS001G038082P04U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082P04LogArgument := by
  have hBridge1 : q11EdgeS001G038082P04U = N3.frac (2066410985507312874691) (1254542340027424045000) := rfl
  have hInt2 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2066410985507312874691 : Int) * (2066410985507312874691 : Int) * (1573876482921484851173882678244162025000000 : Int) = (4270054361025304019444188114097246268345481 : Int) * 1254542340027424045000 * 1254542340027424045000 := rfl
  have hBridge6 : (q11EdgeS001G038082P04U * q11EdgeS001G038082P04U) = N3.frac (4270054361025304019444188114097246268345481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04U ^ 2) = (q11EdgeS001G038082P04U * q11EdgeS001G038082P04U) := pow_two q11EdgeS001G038082P04U
  have hBridge8 : (q11EdgeS001G038082P04U ^ 2) = N3.frac (4270054361025304019444188114097246268345481) (1573876482921484851173882678244162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt10 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34511219435000000 : Int) * (34511219435000000 : Int) * (62955059316859394046955307129766481 : Int) = (1191024266890721719225000000000000 : Int) * 250908468005484809 * 250908468005484809 := rfl
  have hBridge14 : (q11EdgeS001G038082Y * q11EdgeS001G038082Y) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G038082Y ^ 2) = (q11EdgeS001G038082Y * q11EdgeS001G038082Y) := pow_two q11EdgeS001G038082Y
  have hBridge16 : (q11EdgeS001G038082Y ^ 2) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := hBridge15.trans hBridge14
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4270054361025304019444188114097246268345481 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 1573876482921484851173882678244162025000000) * (1573876482921484851173882678244162025000000 : Int) = (4299829967697572062424813114097246268345481 : Int) * 1573876482921484851173882678244162025000000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082P04U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (4299829967697572062424813114097246268345481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082P04LogArgument = N3.frac (4299829967697572062424813114097246268345481) (1573876482921484851173882678244162025000000) := rfl
  have hInt23 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4299829967697572062424813114097246268345481 : Int) * 1573876482921484851173882678244162025000000 = (4299829967697572062424813114097246268345481 : Int) * 1573876482921484851173882678244162025000000 := rfl
  have hBridge26 : ((q11EdgeS001G038082P04U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082P04AtanArgument_exact : q11EdgeS001G038082P04U / q11EdgeS001G038082Y = q11EdgeS001G038082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G038082P04U = N3.frac (2066410985507312874691) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2066410985507312874691 : Int) * 250908468005484809 * (172556097175000000000 : Int) = (2066410985507312874691 : Int) * 1254542340027424045000 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082P04U / q11EdgeS001G038082Y) = N3.frac (2066410985507312874691) (172556097175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082P04AtanArgument = N3.frac (2066410985507312874691) (172556097175000000000) := rfl
  have hInt10 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2066410985507312874691 : Int) * 172556097175000000000 = (2066410985507312874691 : Int) * 172556097175000000000 := rfl
  have hBridge13 : (q11EdgeS001G038082P04U / q11EdgeS001G038082Y) = q11EdgeS001G038082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082P04LogK : Int := 2
def q11EdgeS001G038082P04LogDown : Rat := ((750966339837 : Rat) / 1099511627776)
def q11EdgeS001G038082P04LogUp : Rat := ((375483169919 : Rat) / 549755813888)
def q11EdgeS001G038082P04LogY : Rat := ((-348545287939 : Rat) / 1850477967613)
theorem q11EdgeS001G038082P04LogK_exact : logRed q11EdgeS001G038082P04LogArgument = q11EdgeS001G038082P04LogK := by
  have hBridge1 : q11EdgeS001G038082P04LogArgument = N3.frac (4299829967697572062424813114097246268345481) (1573876482921484851173882678244162025000000) := rfl
  have hInt2 : (1573876482921484851173882678244162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-679279709743347542714299362312982965147079 : Int) * 4299829967697572062424813114097246268345481 + (1855791915120102833097425753229433651431246 : Int) * 1573876482921484851173882678244162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082P04LogArgument.num = (4299829967697572062424813114097246268345481 : Int) ∧ q11EdgeS001G038082P04LogArgument.den = (1573876482921484851173882678244162025000000 : Nat) := N3.canonical hInt2 (-679279709743347542714299362312982965147079) (1855791915120102833097425753229433651431246) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4299829967697572062424813114097246268345481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4299829967697572062424813114097246268345481 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4299829967697572062424813114097246268345481 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1573876482921484851173882678244162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573876482921484851173882678244162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573876482921484851173882678244162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3147752965842969702347765356488324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4299829967697572062424813114097246268345481 : Int) * 1 * (3147752965842969702347765356488324050000000 : Int) = (4299829967697572062424813114097246268345481 : Int) * 1573876482921484851173882678244162025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082P04LogArgument / pow2z (1 : Int)) = N3.frac (4299829967697572062424813114097246268345481) (3147752965842969702347765356488324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3147752965842969702347765356488324050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3147752965842969702347765356488324049999999 rfl
  have hInt41 : (4 : Int) * 3147752965842969702347765356488324050000000 < (4299829967697572062424813114097246268345481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308478039720837377883377916338442605036442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G038082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G038082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4299829967697572062424813114097246268345481 : Int) - (Nat.log2 1573876482921484851173882678244162025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G038082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G038082P04LogDown_exact : rdn (q11EdgeS001G038082P04LogArgument / pow2z q11EdgeS001G038082P04LogK) = q11EdgeS001G038082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G038082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P04LogArgument = N3.frac (4299829967697572062424813114097246268345481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6295505931685939404695530712976648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4299829967697572062424813114097246268345481 : Int) * 1 * (6295505931685939404695530712976648100000000 : Int) = (4299829967697572062424813114097246268345481 : Int) * 1573876482921484851173882678244162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P04LogArgument / pow2z q11EdgeS001G038082P04LogK) = N3.frac (4299829967697572062424813114097246268345481) (6295505931685939404695530712976648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6295505931685939404695530712976648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750966339837 : Int) * 6295505931685939404695530712976648100000000 ≤ (4299829967697572062424813114097246268345481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2870479898594361777362434357921156943680256 rfl
  have hInt18 : (4299829967697572062424813114097246268345481 : Int) * 1099511627776 < ((750966339837 : Int)+1) * 6295505931685939404695530712976648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3425026033091577627333096355055491156319743 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082P04LogArgument / pow2z q11EdgeS001G038082P04LogK)) = N3.frac (750966339837) 1099511627776 := root129_rdn_cert (750966339837 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P04LogDown = N3.frac (750966339837) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750966339837 : Int) * 1099511627776 = (750966339837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082P04LogArgument / pow2z q11EdgeS001G038082P04LogK)) = q11EdgeS001G038082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P04LogUp_exact : rup (q11EdgeS001G038082P04LogArgument / pow2z q11EdgeS001G038082P04LogK) = q11EdgeS001G038082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G038082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P04LogArgument = N3.frac (4299829967697572062424813114097246268345481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6295505931685939404695530712976648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4299829967697572062424813114097246268345481 : Int) * 1 * (6295505931685939404695530712976648100000000 : Int) = (4299829967697572062424813114097246268345481 : Int) * 1573876482921484851173882678244162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P04LogArgument / pow2z q11EdgeS001G038082P04LogK) = N3.frac (4299829967697572062424813114097246268345481) (6295505931685939404695530712976648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6295505931685939404695530712976648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750966339838 : Int)-1) * 6295505931685939404695530712976648100000000 < (4299829967697572062424813114097246268345481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2870479898594361777362434357921156943680255 rfl
  have hInt18 : (4299829967697572062424813114097246268345481 : Int) * 1099511627776 ≤ (750966339838 : Int) * 6295505931685939404695530712976648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3425026033091577627333096355055491156319744 rfl
  have hBridge19 : (rup (q11EdgeS001G038082P04LogArgument / pow2z q11EdgeS001G038082P04LogK)) = N3.frac (750966339838) 1099511627776 := root129_rup_cert (750966339838 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P04LogUp = N3.frac (375483169919) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750966339838 : Int) * 549755813888 = (375483169919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082P04LogArgument / pow2z q11EdgeS001G038082P04LogK)) = q11EdgeS001G038082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P04LogY_exact : logCoordinate q11EdgeS001G038082P04LogDown = q11EdgeS001G038082P04LogY := by
  have hBridge1 : q11EdgeS001G038082P04LogDown = N3.frac (750966339837) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750966339837 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-348545287939 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082P04LogDown - (1 : Rat)) = N3.frac (-348545287939) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((750966339837 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1850477967613 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082P04LogDown + (1 : Rat)) = N3.frac (1850477967613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-348545287939 : Int) * 1099511627776 * (1850477967613 : Int) = (-348545287939 : Int) * 1099511627776 * (1850477967613 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082P04LogDown - (1 : Rat)) / (q11EdgeS001G038082P04LogDown + (1 : Rat))) = N3.frac (-348545287939) (1850477967613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082P04LogDown = ((q11EdgeS001G038082P04LogDown - (1 : Rat)) / (q11EdgeS001G038082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082P04LogDown = N3.frac (-348545287939) (1850477967613) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt23 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-348545287939 : Int) * 1850477967613 = (-348545287939 : Int) * 1850477967613 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082P04LogDown = q11EdgeS001G038082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082P04LogH0 : Rat := ((1651045371583870822519574619218605693069031799012112581665118380719767637988033787311416531576081394267442467441462290693318732 : Rat) / 1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785)
def q11EdgeS001G038082P04LogH1 : Rat := ((162269428305966791007549327814483452713188257487084559804487490449792379040408162524955982597857139907 : Rat) / 476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265)
def q11EdgeS001G038082P04LogH2 : Rat := ((28550236040377791928526568078796944135762423509723902622834310222374919356512 : Rat) / 139125503995468170478727984451131658588647945215045000973343806896891341265185)
def q11EdgeS001G038082P04LogH3 : Rat := ((1193797255877076083785651298499004571112678055483295 : Rat) / 8125852018867425246925421696301079372808755240591173)
def q11EdgeS001G038082P04LogH4 : Rat := ((38760310154532853615904948 : Rat) / 339002602153492768614859131)
def q11EdgeS001G038082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P04LogP1 : Rat := ((121483817744480418867721 : Rat) / 3424268708621139076917769)
def q11EdgeS001G038082P04LogP2 : Rat := ((14758317973774135485870224419571310327695733841 : Rat) / 11725616188841883473196856704619162154125187937361)
def q11EdgeS001G038082P04LogP3 : Rat := ((1792896810941066621597048283766696669871052058766224972622895402246361 : Rat) / 40151660604752718752879649192245788914472711461773449054356077026519867609)
def q11EdgeS001G038082P04LogP4 : Rat := ((217807949415024704038910526944289052760749587007759964242168730441657533543897397591512613281 : Rat) / 137490075008030856308162221955239566800189492629208608252890981044065832818206179690848701659644321)
def q11EdgeS001G038082P04LogP5 : Rat := ((26460141230033871609159146152242629058122305673648636755397069542731966579631611048958831637306470900216147766802601 : Rat) / 470802961595973368230327408945863550003834720243143924103863692926878633893434943269300640805943710343568930108057504839849)
def q11EdgeS001G038082P04LogP6 : Rat := ((3214478974682646788603256333046652550611680123055559461876785236897766731188146485941989595347160296904835952800168070793439872324937742321 : Rat) / 1612155849319251460608346229572208024473411687784829829861201685302549416490505490685340341434290661384633567772706573375587814272523163998887376881)
theorem q11EdgeS001G038082P04LogH6_exact : hsum (q11EdgeS001G038082P04LogY ^ 2) 6 0 = q11EdgeS001G038082P04LogH6 := by
  have hBridge1 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt2 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge6 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge8 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082P04LogH5_exact : hsum (q11EdgeS001G038082P04LogY ^ 2) 5 1 = q11EdgeS001G038082P04LogH5 := by
  have hBridge1 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt2 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge6 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge8 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121483817744480418867721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3424268708621139076917769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH6)) = q11EdgeS001G038082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P04LogY ^ 2) 5 0 q11EdgeS001G038082P04LogH6 q11EdgeS001G038082P04LogH5 q11EdgeS001G038082P04LogH6_exact hBridge32
theorem q11EdgeS001G038082P04LogH4_exact : hsum (q11EdgeS001G038082P04LogY ^ 2) 4 2 = q11EdgeS001G038082P04LogH4 := by
  have hBridge1 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt2 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge6 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge8 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P04LogH4 = N3.frac (38760310154532853615904948) (339002602153492768614859131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37666955794832529846095459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121483817744480418867721 : Int) * (1 : Int) * (37666955794832529846095459 : Int) = (121483817744480418867721 : Int) * 3424268708621139076917769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH5) = N3.frac (121483817744480418867721) (37666955794832529846095459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37666955794832529846095459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339002602153492768614859131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37666955794832529846095459 + (121483817744480418867721 : Int) * 9) * (339002602153492768614859131 : Int) = (38760310154532853615904948 : Int) * 9 * 37666955794832529846095459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH5)) = N3.frac (38760310154532853615904948) (339002602153492768614859131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339002602153492768614859131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339002602153492768614859131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38760310154532853615904948 : Int) * 339002602153492768614859131 = (38760310154532853615904948 : Int) * 339002602153492768614859131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH5)) = q11EdgeS001G038082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P04LogY ^ 2) 4 1 q11EdgeS001G038082P04LogH5 q11EdgeS001G038082P04LogH4 q11EdgeS001G038082P04LogH5_exact hBridge32
theorem q11EdgeS001G038082P04LogH3_exact : hsum (q11EdgeS001G038082P04LogY ^ 2) 3 3 = q11EdgeS001G038082P04LogH3 := by
  have hBridge1 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt2 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge6 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge8 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P04LogH3 = N3.frac (1193797255877076083785651298499004571112678055483295) (8125852018867425246925421696301079372808755240591173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P04LogH4 = N3.frac (38760310154532853615904948) (339002602153492768614859131) := rfl
  have hInt19 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339002602153492768614859131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1160836002695346463846488813757297053258393605798739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121483817744480418867721 : Int) * (38760310154532853615904948 : Int) * (1160836002695346463846488813757297053258393605798739 : Int) = (4708750454532802848451783534529645407754921383508 : Int) * 3424268708621139076917769 * 339002602153492768614859131 := rfl
  have hBridge23 : ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH4) = N3.frac (4708750454532802848451783534529645407754921383508) (1160836002695346463846488813757297053258393605798739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1160836002695346463846488813757297053258393605798739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8125852018867425246925421696301079372808755240591173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1160836002695346463846488813757297053258393605798739 + (4708750454532802848451783534529645407754921383508 : Int) * 7) * (8125852018867425246925421696301079372808755240591173 : Int) = (1193797255877076083785651298499004571112678055483295 : Int) * 7 * 1160836002695346463846488813757297053258393605798739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH4)) = N3.frac (1193797255877076083785651298499004571112678055483295) (8125852018867425246925421696301079372808755240591173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8125852018867425246925421696301079372808755240591173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8125852018867425246925421696301079372808755240591173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1193797255877076083785651298499004571112678055483295 : Int) * 8125852018867425246925421696301079372808755240591173 = (1193797255877076083785651298499004571112678055483295 : Int) * 8125852018867425246925421696301079372808755240591173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH4)) = q11EdgeS001G038082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P04LogY ^ 2) 3 2 q11EdgeS001G038082P04LogH4 q11EdgeS001G038082P04LogH3 q11EdgeS001G038082P04LogH4_exact hBridge32
theorem q11EdgeS001G038082P04LogH2_exact : hsum (q11EdgeS001G038082P04LogY ^ 2) 2 4 = q11EdgeS001G038082P04LogH2 := by
  have hBridge1 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt2 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge6 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge8 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P04LogH2 = N3.frac (28550236040377791928526568078796944135762423509723902622834310222374919356512) (139125503995468170478727984451131658588647945215045000973343806896891341265185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P04LogH3 = N3.frac (1193797255877076083785651298499004571112678055483295) (8125852018867425246925421696301079372808755240591173) := rfl
  have hInt19 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8125852018867425246925421696301079372808755240591173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27825100799093634095745596890226331717729589043009000194668761379378268253037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121483817744480418867721 : Int) * (1193797255877076083785651298499004571112678055483295 : Int) * (27825100799093634095745596890226331717729589043009000194668761379378268253037 : Int) = (145027048256831566556194237714122483606566893342980485633109768599330220695 : Int) * 3424268708621139076917769 * 8125852018867425246925421696301079372808755240591173 := rfl
  have hBridge23 : ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH3) = N3.frac (145027048256831566556194237714122483606566893342980485633109768599330220695) (27825100799093634095745596890226331717729589043009000194668761379378268253037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27825100799093634095745596890226331717729589043009000194668761379378268253037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139125503995468170478727984451131658588647945215045000973343806896891341265185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27825100799093634095745596890226331717729589043009000194668761379378268253037 + (145027048256831566556194237714122483606566893342980485633109768599330220695 : Int) * 5) * (139125503995468170478727984451131658588647945215045000973343806896891341265185 : Int) = (28550236040377791928526568078796944135762423509723902622834310222374919356512 : Int) * 5 * 27825100799093634095745596890226331717729589043009000194668761379378268253037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH3)) = N3.frac (28550236040377791928526568078796944135762423509723902622834310222374919356512) (139125503995468170478727984451131658588647945215045000973343806896891341265185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139125503995468170478727984451131658588647945215045000973343806896891341265185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139125503995468170478727984451131658588647945215045000973343806896891341265185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28550236040377791928526568078796944135762423509723902622834310222374919356512 : Int) * 139125503995468170478727984451131658588647945215045000973343806896891341265185 = (28550236040377791928526568078796944135762423509723902622834310222374919356512 : Int) * 139125503995468170478727984451131658588647945215045000973343806896891341265185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH3)) = q11EdgeS001G038082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P04LogY ^ 2) 2 3 q11EdgeS001G038082P04LogH3 q11EdgeS001G038082P04LogH2 q11EdgeS001G038082P04LogH3_exact hBridge32
theorem q11EdgeS001G038082P04LogH1_exact : hsum (q11EdgeS001G038082P04LogY ^ 2) 1 5 = q11EdgeS001G038082P04LogH1 := by
  have hBridge1 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt2 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge6 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge8 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P04LogH1 = N3.frac (162269428305966791007549327814483452713188257487084559804487490449792379040408162524955982597857139907) (476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P04LogH2 = N3.frac (28550236040377791928526568078796944135762423509723902622834310222374919356512) (139125503995468170478727984451131658588647945215045000973343806896891341265185) := rfl
  have hInt19 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139125503995468170478727984451131658588647945215045000973343806896891341265185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121483817744480418867721 : Int) * (28550236040377791928526568078796944135762423509723902622834310222374919356512 : Int) * (476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 : Int) = (3468391671691151971621961456181753058969393500348617272398407343896342135380024982025732180967949152 : Int) * 3424268708621139076917769 * 139125503995468170478727984451131658588647945215045000973343806896891341265185 := rfl
  have hBridge23 : ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH2) = N3.frac (3468391671691151971621961456181753058969393500348617272398407343896342135380024982025732180967949152) (476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 + (3468391671691151971621961456181753058969393500348617272398407343896342135380024982025732180967949152 : Int) * 3) * (476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 : Int) = (162269428305966791007549327814483452713188257487084559804487490449792379040408162524955982597857139907 : Int) * 3 * 476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH2)) = N3.frac (162269428305966791007549327814483452713188257487084559804487490449792379040408162524955982597857139907) (476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162269428305966791007549327814483452713188257487084559804487490449792379040408162524955982597857139907 : Int) * 476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 = (162269428305966791007549327814483452713188257487084559804487490449792379040408162524955982597857139907 : Int) * 476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH2)) = q11EdgeS001G038082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P04LogY ^ 2) 1 4 q11EdgeS001G038082P04LogH2 q11EdgeS001G038082P04LogH1 q11EdgeS001G038082P04LogH2_exact hBridge32
theorem q11EdgeS001G038082P04LogH0_exact : hsum (q11EdgeS001G038082P04LogY ^ 2) 0 6 = q11EdgeS001G038082P04LogH0 := by
  have hBridge1 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt2 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge6 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge8 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P04LogH0 = N3.frac (1651045371583870822519574619218605693069031799012112581665118380719767637988033787311416531576081394267442467441462290693318732) (1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P04LogH1 = N3.frac (162269428305966791007549327814483452713188257487084559804487490449792379040408162524955982597857139907) (476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265) := rfl
  have hInt19 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121483817744480418867721 : Int) * (162269428305966791007549327814483452713188257487084559804487490449792379040408162524955982597857139907 : Int) * (1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 : Int) = (19713109653823101601490147221188492305744493369618884645230684728133171547281708883289811183486437926976124617043036423241947 : Int) * 3424268708621139076917769 * 476403109902826917107782099074905098962656591960207827596267249317688110715084412628790751250667572265 := rfl
  have hBridge23 : ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH1) = N3.frac (19713109653823101601490147221188492305744493369618884645230684728133171547281708883289811183486437926976124617043036423241947) (1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 + (19713109653823101601490147221188492305744493369618884645230684728133171547281708883289811183486437926976124617043036423241947 : Int) * 1) * (1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 : Int) = (1651045371583870822519574619218605693069031799012112581665118380719767637988033787311416531576081394267442467441462290693318732 : Int) * 1 * 1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH1)) = N3.frac (1651045371583870822519574619218605693069031799012112581665118380719767637988033787311416531576081394267442467441462290693318732) (1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1651045371583870822519574619218605693069031799012112581665118380719767637988033787311416531576081394267442467441462290693318732 : Int) * 1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 = (1651045371583870822519574619218605693069031799012112581665118380719767637988033787311416531576081394267442467441462290693318732 : Int) * 1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P04LogY ^ 2) * q11EdgeS001G038082P04LogH1)) = q11EdgeS001G038082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P04LogY ^ 2) 0 5 q11EdgeS001G038082P04LogH1 q11EdgeS001G038082P04LogH0 q11EdgeS001G038082P04LogH1_exact hBridge32
theorem q11EdgeS001G038082P04LogP0_exact : (q11EdgeS001G038082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P04LogP0 := by
  have hBridge1 : q11EdgeS001G038082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082P04LogP1_exact : (q11EdgeS001G038082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P04LogP1 := by
  have hBridge1 : q11EdgeS001G038082P04LogP1 = N3.frac (121483817744480418867721) (3424268708621139076917769) := rfl
  have hBridge2 : q11EdgeS001G038082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt4 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge8 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge10 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121483817744480418867721 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1 * 3424268708621139076917769 := rfl
  have hBridge15 : (q11EdgeS001G038082P04LogP0 * (q11EdgeS001G038082P04LogY ^ 2)) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121483817744480418867721 : Int) * 3424268708621139076917769 = (121483817744480418867721 : Int) * 3424268708621139076917769 := rfl
  have hBridge19 : (q11EdgeS001G038082P04LogP0 * (q11EdgeS001G038082P04LogY ^ 2)) = q11EdgeS001G038082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P04LogY ^ 2) 0 q11EdgeS001G038082P04LogP0 q11EdgeS001G038082P04LogP1 q11EdgeS001G038082P04LogP0_exact hBridge19
theorem q11EdgeS001G038082P04LogP2_exact : (q11EdgeS001G038082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P04LogP2 := by
  have hBridge1 : q11EdgeS001G038082P04LogP2 = N3.frac (14758317973774135485870224419571310327695733841) (11725616188841883473196856704619162154125187937361) := rfl
  have hBridge2 : q11EdgeS001G038082P04LogP1 = N3.frac (121483817744480418867721) (3424268708621139076917769) := rfl
  have hBridge3 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt4 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge8 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge10 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge9.trans hBridge8
  have hInt11 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11725616188841883473196856704619162154125187937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121483817744480418867721 : Int) * (121483817744480418867721 : Int) * (11725616188841883473196856704619162154125187937361 : Int) = (14758317973774135485870224419571310327695733841 : Int) * 3424268708621139076917769 * 3424268708621139076917769 := rfl
  have hBridge15 : (q11EdgeS001G038082P04LogP1 * (q11EdgeS001G038082P04LogY ^ 2)) = N3.frac (14758317973774135485870224419571310327695733841) (11725616188841883473196856704619162154125187937361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11725616188841883473196856704619162154125187937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11725616188841883473196856704619162154125187937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14758317973774135485870224419571310327695733841 : Int) * 11725616188841883473196856704619162154125187937361 = (14758317973774135485870224419571310327695733841 : Int) * 11725616188841883473196856704619162154125187937361 := rfl
  have hBridge19 : (q11EdgeS001G038082P04LogP1 * (q11EdgeS001G038082P04LogY ^ 2)) = q11EdgeS001G038082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P04LogY ^ 2) 1 q11EdgeS001G038082P04LogP1 q11EdgeS001G038082P04LogP2 q11EdgeS001G038082P04LogP1_exact hBridge19
theorem q11EdgeS001G038082P04LogP3_exact : (q11EdgeS001G038082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P04LogP3 := by
  have hBridge1 : q11EdgeS001G038082P04LogP3 = N3.frac (1792896810941066621597048283766696669871052058766224972622895402246361) (40151660604752718752879649192245788914472711461773449054356077026519867609) := rfl
  have hBridge2 : q11EdgeS001G038082P04LogP2 = N3.frac (14758317973774135485870224419571310327695733841) (11725616188841883473196856704619162154125187937361) := rfl
  have hBridge3 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt4 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge8 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge10 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge9.trans hBridge8
  have hInt11 : (11725616188841883473196856704619162154125187937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40151660604752718752879649192245788914472711461773449054356077026519867609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14758317973774135485870224419571310327695733841 : Int) * (121483817744480418867721 : Int) * (40151660604752718752879649192245788914472711461773449054356077026519867609 : Int) = (1792896810941066621597048283766696669871052058766224972622895402246361 : Int) * 11725616188841883473196856704619162154125187937361 * 3424268708621139076917769 := rfl
  have hBridge15 : (q11EdgeS001G038082P04LogP2 * (q11EdgeS001G038082P04LogY ^ 2)) = N3.frac (1792896810941066621597048283766696669871052058766224972622895402246361) (40151660604752718752879649192245788914472711461773449054356077026519867609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40151660604752718752879649192245788914472711461773449054356077026519867609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40151660604752718752879649192245788914472711461773449054356077026519867609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1792896810941066621597048283766696669871052058766224972622895402246361 : Int) * 40151660604752718752879649192245788914472711461773449054356077026519867609 = (1792896810941066621597048283766696669871052058766224972622895402246361 : Int) * 40151660604752718752879649192245788914472711461773449054356077026519867609 := rfl
  have hBridge19 : (q11EdgeS001G038082P04LogP2 * (q11EdgeS001G038082P04LogY ^ 2)) = q11EdgeS001G038082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P04LogY ^ 2) 2 q11EdgeS001G038082P04LogP2 q11EdgeS001G038082P04LogP3 q11EdgeS001G038082P04LogP2_exact hBridge19
theorem q11EdgeS001G038082P04LogP4_exact : (q11EdgeS001G038082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P04LogP4 := by
  have hBridge1 : q11EdgeS001G038082P04LogP4 = N3.frac (217807949415024704038910526944289052760749587007759964242168730441657533543897397591512613281) (137490075008030856308162221955239566800189492629208608252890981044065832818206179690848701659644321) := rfl
  have hBridge2 : q11EdgeS001G038082P04LogP3 = N3.frac (1792896810941066621597048283766696669871052058766224972622895402246361) (40151660604752718752879649192245788914472711461773449054356077026519867609) := rfl
  have hBridge3 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt4 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge8 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge10 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge9.trans hBridge8
  have hInt11 : (40151660604752718752879649192245788914472711461773449054356077026519867609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137490075008030856308162221955239566800189492629208608252890981044065832818206179690848701659644321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1792896810941066621597048283766696669871052058766224972622895402246361 : Int) * (121483817744480418867721 : Int) * (137490075008030856308162221955239566800189492629208608252890981044065832818206179690848701659644321 : Int) = (217807949415024704038910526944289052760749587007759964242168730441657533543897397591512613281 : Int) * 40151660604752718752879649192245788914472711461773449054356077026519867609 * 3424268708621139076917769 := rfl
  have hBridge15 : (q11EdgeS001G038082P04LogP3 * (q11EdgeS001G038082P04LogY ^ 2)) = N3.frac (217807949415024704038910526944289052760749587007759964242168730441657533543897397591512613281) (137490075008030856308162221955239566800189492629208608252890981044065832818206179690848701659644321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137490075008030856308162221955239566800189492629208608252890981044065832818206179690848701659644321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137490075008030856308162221955239566800189492629208608252890981044065832818206179690848701659644321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217807949415024704038910526944289052760749587007759964242168730441657533543897397591512613281 : Int) * 137490075008030856308162221955239566800189492629208608252890981044065832818206179690848701659644321 = (217807949415024704038910526944289052760749587007759964242168730441657533543897397591512613281 : Int) * 137490075008030856308162221955239566800189492629208608252890981044065832818206179690848701659644321 := rfl
  have hBridge19 : (q11EdgeS001G038082P04LogP3 * (q11EdgeS001G038082P04LogY ^ 2)) = q11EdgeS001G038082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P04LogY ^ 2) 3 q11EdgeS001G038082P04LogP3 q11EdgeS001G038082P04LogP4 q11EdgeS001G038082P04LogP3_exact hBridge19
theorem q11EdgeS001G038082P04LogP5_exact : (q11EdgeS001G038082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P04LogP5 := by
  have hBridge1 : q11EdgeS001G038082P04LogP5 = N3.frac (26460141230033871609159146152242629058122305673648636755397069542731966579631611048958831637306470900216147766802601) (470802961595973368230327408945863550003834720243143924103863692926878633893434943269300640805943710343568930108057504839849) := rfl
  have hBridge2 : q11EdgeS001G038082P04LogP4 = N3.frac (217807949415024704038910526944289052760749587007759964242168730441657533543897397591512613281) (137490075008030856308162221955239566800189492629208608252890981044065832818206179690848701659644321) := rfl
  have hBridge3 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt4 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge8 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge10 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge9.trans hBridge8
  have hInt11 : (137490075008030856308162221955239566800189492629208608252890981044065832818206179690848701659644321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (470802961595973368230327408945863550003834720243143924103863692926878633893434943269300640805943710343568930108057504839849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217807949415024704038910526944289052760749587007759964242168730441657533543897397591512613281 : Int) * (121483817744480418867721 : Int) * (470802961595973368230327408945863550003834720243143924103863692926878633893434943269300640805943710343568930108057504839849 : Int) = (26460141230033871609159146152242629058122305673648636755397069542731966579631611048958831637306470900216147766802601 : Int) * 137490075008030856308162221955239566800189492629208608252890981044065832818206179690848701659644321 * 3424268708621139076917769 := rfl
  have hBridge15 : (q11EdgeS001G038082P04LogP4 * (q11EdgeS001G038082P04LogY ^ 2)) = N3.frac (26460141230033871609159146152242629058122305673648636755397069542731966579631611048958831637306470900216147766802601) (470802961595973368230327408945863550003834720243143924103863692926878633893434943269300640805943710343568930108057504839849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (470802961595973368230327408945863550003834720243143924103863692926878633893434943269300640805943710343568930108057504839849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (470802961595973368230327408945863550003834720243143924103863692926878633893434943269300640805943710343568930108057504839849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26460141230033871609159146152242629058122305673648636755397069542731966579631611048958831637306470900216147766802601 : Int) * 470802961595973368230327408945863550003834720243143924103863692926878633893434943269300640805943710343568930108057504839849 = (26460141230033871609159146152242629058122305673648636755397069542731966579631611048958831637306470900216147766802601 : Int) * 470802961595973368230327408945863550003834720243143924103863692926878633893434943269300640805943710343568930108057504839849 := rfl
  have hBridge19 : (q11EdgeS001G038082P04LogP4 * (q11EdgeS001G038082P04LogY ^ 2)) = q11EdgeS001G038082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P04LogY ^ 2) 4 q11EdgeS001G038082P04LogP4 q11EdgeS001G038082P04LogP5 q11EdgeS001G038082P04LogP4_exact hBridge19
theorem q11EdgeS001G038082P04LogP6_exact : (q11EdgeS001G038082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P04LogP6 := by
  have hBridge1 : q11EdgeS001G038082P04LogP6 = N3.frac (3214478974682646788603256333046652550611680123055559461876785236897766731188146485941989595347160296904835952800168070793439872324937742321) (1612155849319251460608346229572208024473411687784829829861201685302549416490505490685340341434290661384633567772706573375587814272523163998887376881) := rfl
  have hBridge2 : q11EdgeS001G038082P04LogP5 = N3.frac (26460141230033871609159146152242629058122305673648636755397069542731966579631611048958831637306470900216147766802601) (470802961595973368230327408945863550003834720243143924103863692926878633893434943269300640805943710343568930108057504839849) := rfl
  have hBridge3 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hInt4 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge8 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge10 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge9.trans hBridge8
  have hInt11 : (470802961595973368230327408945863550003834720243143924103863692926878633893434943269300640805943710343568930108057504839849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1612155849319251460608346229572208024473411687784829829861201685302549416490505490685340341434290661384633567772706573375587814272523163998887376881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26460141230033871609159146152242629058122305673648636755397069542731966579631611048958831637306470900216147766802601 : Int) * (121483817744480418867721 : Int) * (1612155849319251460608346229572208024473411687784829829861201685302549416490505490685340341434290661384633567772706573375587814272523163998887376881 : Int) = (3214478974682646788603256333046652550611680123055559461876785236897766731188146485941989595347160296904835952800168070793439872324937742321 : Int) * 470802961595973368230327408945863550003834720243143924103863692926878633893434943269300640805943710343568930108057504839849 * 3424268708621139076917769 := rfl
  have hBridge15 : (q11EdgeS001G038082P04LogP5 * (q11EdgeS001G038082P04LogY ^ 2)) = N3.frac (3214478974682646788603256333046652550611680123055559461876785236897766731188146485941989595347160296904835952800168070793439872324937742321) (1612155849319251460608346229572208024473411687784829829861201685302549416490505490685340341434290661384633567772706573375587814272523163998887376881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1612155849319251460608346229572208024473411687784829829861201685302549416490505490685340341434290661384633567772706573375587814272523163998887376881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1612155849319251460608346229572208024473411687784829829861201685302549416490505490685340341434290661384633567772706573375587814272523163998887376881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3214478974682646788603256333046652550611680123055559461876785236897766731188146485941989595347160296904835952800168070793439872324937742321 : Int) * 1612155849319251460608346229572208024473411687784829829861201685302549416490505490685340341434290661384633567772706573375587814272523163998887376881 = (3214478974682646788603256333046652550611680123055559461876785236897766731188146485941989595347160296904835952800168070793439872324937742321 : Int) * 1612155849319251460608346229572208024473411687784829829861201685302549416490505490685340341434290661384633567772706573375587814272523163998887376881 := rfl
  have hBridge19 : (q11EdgeS001G038082P04LogP5 * (q11EdgeS001G038082P04LogY ^ 2)) = q11EdgeS001G038082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P04LogY ^ 2) 5 q11EdgeS001G038082P04LogP5 q11EdgeS001G038082P04LogP6 q11EdgeS001G038082P04LogP5_exact hBridge19
def q11EdgeS001G038082P04LogPositive : QI := ⟨((552523177591 : Rat) / 549755813888), ((1105046356897 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082P04LogPositive_exact : logPos q11EdgeS001G038082P04LogArgument q11EdgeS001G038082P04LogK = q11EdgeS001G038082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082P04LogArgument q11EdgeS001G038082P04LogK q11EdgeS001G038082P04LogDown q11EdgeS001G038082P04LogUp q11EdgeS001G038082P04LogY q11EdgeS001G038082P04LogH0 q11EdgeS001G038082P04LogP6 q11EdgeS001G038082P04LogPositive
    q11EdgeS001G038082P04LogDown_exact q11EdgeS001G038082P04LogUp_exact q11EdgeS001G038082P04LogY_exact q11EdgeS001G038082P04LogH0_exact q11EdgeS001G038082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P04LogDown = N3.frac (750966339837) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082P04LogUp = N3.frac (375483169919) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082P04LogY = N3.frac (-348545287939) (1850477967613) := rfl
  have hBridge7 : q11EdgeS001G038082P04LogH0 = N3.frac (1651045371583870822519574619218605693069031799012112581665118380719767637988033787311416531576081394267442467441462290693318732) (1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785) := rfl
  have hBridge8 : q11EdgeS001G038082P04LogP6 = N3.frac (3214478974682646788603256333046652550611680123055559461876785236897766731188146485941989595347160296904835952800168070793439872324937742321) (1612155849319251460608346229572208024473411687784829829861201685302549416490505490685340341434290661384633567772706573375587814272523163998887376881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (750966339837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750966339836 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1850477967613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1850477967612 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-348545287939 : Int) * 1 < (0 : Int) * 1850477967613 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348545287938 rfl
  have hBridge16 : q11EdgeS001G038082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G038082P04LogY) = N3.frac (348545287939) (1850477967613) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-348545287939) (1850477967613))
  have hInt18 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-348545287939 : Int) * (1651045371583870822519574619218605693069031799012112581665118380719767637988033787311416531576081394267442467441462290693318732 : Int) * (3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205 : Int) = (-575464084439053504323265901119345204476850344990623955525153338080492837451713151034918359660149975050246318787501106736913297388442373348 : Int) * 1850477967613 * 1631332261930047720918084471997417200763287305642493697019887695991634466440752078428126720392594956340466342824419254270076785 := rfl
  have hBridge22 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogH0) = N3.frac (-575464084439053504323265901119345204476850344990623955525153338080492837451713151034918359660149975050246318787501106736913297388442373348) (3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-575464084439053504323265901119345204476850344990623955525153338080492837451713151034918359660149975050246318787501106736913297388442373348 : Int) * (3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205 : Int) = (-1150928168878107008646531802238690408953700689981247911050306676160985674903426302069836719320299950100492637575002213473826594776884746696 : Int) * 1 * 3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogH0)) = N3.frac (-1150928168878107008646531802238690408953700689981247911050306676160985674903426302069836719320299950100492637575002213473826594776884746696) (3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1612155849319251460608346229572208024473411687784829829861201685302549416490505490685340341434290661384633567772706573375587814272523163998887376881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2983258879523698312421014259483811023556408624568312001614613072500552057234849667514425897510525676465342304960775155032263195464227578626125402964033642955053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348545287939 : Int) * (3214478974682646788603256333046652550611680123055559461876785236897766731188146485941989595347160296904835952800168070793439872324937742321 : Int) * (2983258879523698312421014259483811023556408624568312001614613072500552057234849667514425897510525676465342304960775155032263195464227578626125402964033642955053 : Int) = (1120391499804624616080355642234770794373036819066962925134580003734196432428027328526361779160818080350684777650293993562293636491778822767521531166419 : Int) * 1850477967613 * 1612155849319251460608346229572208024473411687784829829861201685302549416490505490685340341434290661384633567772706573375587814272523163998887376881 := rfl
  have hBridge32 : ((-q11EdgeS001G038082P04LogY) * q11EdgeS001G038082P04LogP6) = N3.frac (1120391499804624616080355642234770794373036819066962925134580003734196432428027328526361779160818080350684777650293993562293636491778822767521531166419) (2983258879523698312421014259483811023556408624568312001614613072500552057234849667514425897510525676465342304960775155032263195464227578626125402964033642955053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1850477967613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-348545287939 : Int) * (-348545287939 : Int) * (3424268708621139076917769 : Int) = (121483817744480418867721 : Int) * 1850477967613 * 1850477967613 := rfl
  have hBridge37 : (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) = N3.frac (121483817744480418867721) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G038082P04LogY ^ 2) = (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogY) := pow_two q11EdgeS001G038082P04LogY
  have hBridge39 : (q11EdgeS001G038082P04LogY ^ 2) = N3.frac (121483817744480418867721) (3424268708621139076917769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3424268708621139076917769 - (121483817744480418867721 : Int) * 1) * (3424268708621139076917769 : Int) = (3302784890876658658050048 : Int) * 1 * 3424268708621139076917769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G038082P04LogY ^ 2)) = N3.frac (3302784890876658658050048) (3424268708621139076917769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2983258879523698312421014259483811023556408624568312001614613072500552057234849667514425897510525676465342304960775155032263195464227578626125402964033642955053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3424268708621139076917769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2877420901011026131995911243926877190944158333794247542518717921838712583928643051243955308432175622339208067497104300263843090777416316781017812108555610750976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3302784890876658658050048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1120391499804624616080355642234770794373036819066962925134580003734196432428027328526361779160818080350684777650293993562293636491778822767521531166419 : Int) * 3424268708621139076917769 * (2877420901011026131995911243926877190944158333794247542518717921838712583928643051243955308432175622339208067497104300263843090777416316781017812108555610750976 : Int) = (1120391499804624616080355642234770794373036819066962925134580003734196432428027328526361779160818080350684777650293993562293636491778822767521531166419 : Int) * 2983258879523698312421014259483811023556408624568312001614613072500552057234849667514425897510525676465342304960775155032263195464227578626125402964033642955053 * (3302784890876658658050048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G038082P04LogY) * q11EdgeS001G038082P04LogP6) / ((1 : Rat) - (q11EdgeS001G038082P04LogY ^ 2))) = N3.frac (1120391499804624616080355642234770794373036819066962925134580003734196432428027328526361779160818080350684777650293993562293636491778822767521531166419) (2877420901011026131995911243926877190944158333794247542518717921838712583928643051243955308432175622339208067497104300263843090777416316781017812108555610750976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2877420901011026131995911243926877190944158333794247542518717921838712583928643051243955308432175622339208067497104300263843090777416316781017812108555610750976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1438710450505513065997955621963438595472079166897123771259358960919356291964321525621977654216087811169604033748552150131921545388708158390508906054277805375488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1120391499804624616080355642234770794373036819066962925134580003734196432428027328526361779160818080350684777650293993562293636491778822767521531166419 : Int) * (1438710450505513065997955621963438595472079166897123771259358960919356291964321525621977654216087811169604033748552150131921545388708158390508906054277805375488 : Int) = (1120391499804624616080355642234770794373036819066962925134580003734196432428027328526361779160818080350684777650293993562293636491778822767521531166419 : Int) * 1 * 2877420901011026131995911243926877190944158333794247542518717921838712583928643051243955308432175622339208067497104300263843090777416316781017812108555610750976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G038082P04LogY) * q11EdgeS001G038082P04LogP6) / ((1 : Rat) - (q11EdgeS001G038082P04LogY ^ 2)))) = N3.frac (1120391499804624616080355642234770794373036819066962925134580003734196432428027328526361779160818080350684777650293993562293636491778822767521531166419) (1438710450505513065997955621963438595472079166897123771259358960919356291964321525621977654216087811169604033748552150131921545388708158390508906054277805375488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G038082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G038082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G038082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G038082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((375483169919 : Int) * 1099511627776 - (750966339837 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G038082P04LogUp - q11EdgeS001G038082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750966339837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (750966339837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (750966339837 : Int) = (1 : Int) * 1099511627776 * (750966339837 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G038082P04LogUp - q11EdgeS001G038082P04LogDown) / q11EdgeS001G038082P04LogDown) = N3.frac (1) (750966339837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1438710450505513065997955621963438595472079166897123771259358960919356291964321525621977654216087811169604033748552150131921545388708158390508906054277805375488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (237387224333409655889662677623967368252893062538025422257794228551693788174113051727626312945654488842984665568511104771767054989136846134433969498955837886955520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1150928168878107008646531802238690408953700689981247911050306676160985674903426302069836719320299950100492637575002213473826594776884746696 : Int) * 1438710450505513065997955621963438595472079166897123771259358960919356291964321525621977654216087811169604033748552150131921545388708158390508906054277805375488 - (1120391499804624616080355642234770794373036819066962925134580003734196432428027328526361779160818080350684777650293993562293636491778822767521531166419 : Int) * 3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205) * (237387224333409655889662677623967368252893062538025422257794228551693788174113051727626312945654488842984665568511104771767054989136846134433969498955837886955520 : Int) = (-90506385105220578991609368703613188629542816825882132111786181954097924693320140920895924301379934172585199435959911290296607938864067024495360240321500779855359 : Int) * 3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205 * 1438710450505513065997955621963438595472079166897123771259358960919356291964321525621977654216087811169604033748552150131921545388708158390508906054277805375488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P04LogY) * q11EdgeS001G038082P04LogP6) / ((1 : Rat) - (q11EdgeS001G038082P04LogY ^ 2))))) = N3.frac (-90506385105220578991609368703613188629542816825882132111786181954097924693320140920895924301379934172585199435959911290296607938864067024495360240321500779855359) (237387224333409655889662677623967368252893062538025422257794228551693788174113051727626312945654488842984665568511104771767054989136846134433969498955837886955520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G038082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (237387224333409655889662677623967368252893062538025422257794228551693788174113051727626312945654488842984665568511104771767054989136846134433969498955837886955520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (22639009888974156941381709825894104790963464978983442521838591437501314942752175495875006956639717945383516842700109936882691859162983525699040365119537152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-90506385105220578991609368703613188629542816825882132111786181954097924693320140920895924301379934172585199435959911290296607938864067024495360240321500779855359 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 237387224333409655889662677623967368252893062538025422257794228551693788174113051727626312945654488842984665568511104771767054989136846134433969498955837886955520) * (22639009888974156941381709825894104790963464978983442521838591437501314942752175495875006956639717945383516842700109936882691859162983525699040365119537152000000000000000000000 : Int) = (22752970255860110483150339724015837065821089767137963630423276511799953307349917286747156711683612312101184742896392119909818761181013258298532794332056239166462913029365561393 : Int) * 237387224333409655889662677623967368252893062538025422257794228551693788174113051727626312945654488842984665568511104771767054989136846134433969498955837886955520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P04LogY) * q11EdgeS001G038082P04LogP6) / ((1 : Rat) - (q11EdgeS001G038082P04LogY ^ 2))))) + ((q11EdgeS001G038082P04LogK : Rat) * L2.lo)) = N3.frac (22752970255860110483150339724015837065821089767137963630423276511799953307349917286747156711683612312101184742896392119909818761181013258298532794332056239166462913029365561393) (22639009888974156941381709825894104790963464978983442521838591437501314942752175495875006956639717945383516842700109936882691859162983525699040365119537152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1438710450505513065997955621963438595472079166897123771259358960919356291964321525621977654216087811169604033748552150131921545388708158390508906054277805375488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (237387224333409655889662677623967368252893062538025422257794228551693788174113051727626312945654488842984665568511104771767054989136846134433969498955837886955520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1150928168878107008646531802238690408953700689981247911050306676160985674903426302069836719320299950100492637575002213473826594776884746696 : Int) * 1438710450505513065997955621963438595472079166897123771259358960919356291964321525621977654216087811169604033748552150131921545388708158390508906054277805375488 + (1120391499804624616080355642234770794373036819066962925134580003734196432428027328526361779160818080350684777650293993562293636491778822767521531166419 : Int) * 3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205) * (237387224333409655889662677623967368252893062538025422257794228551693788174113051727626312945654488842984665568511104771767054989136846134433969498955837886955520 : Int) = (-90506384735491384056083245397095826692068454682779981819688416659686523461035318219646905887680547049515232920233934665699590063307166982208348727039395494937089 : Int) * 3018744408557832879380599580198834792253695485650124483630524378520104954109284559968885513246908236264020626138362247748716760908253164205 * 1438710450505513065997955621963438595472079166897123771259358960919356291964321525621977654216087811169604033748552150131921545388708158390508906054277805375488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P04LogY) * q11EdgeS001G038082P04LogP6) / ((1 : Rat) - (q11EdgeS001G038082P04LogY ^ 2))))) = N3.frac (-90506384735491384056083245397095826692068454682779981819688416659686523461035318219646905887680547049515232920233934665699590063307166982208348727039395494937089) (237387224333409655889662677623967368252893062538025422257794228551693788174113051727626312945654488842984665568511104771767054989136846134433969498955837886955520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (237387224333409655889662677623967368252893062538025422257794228551693788174113051727626312945654488842984665568511104771767054989136846134433969498955837886955520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750966339837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (33912460619058522269951811089138195464699008934003631751113461221670541167730435961089473277950641263283523652644443538823864998448120876347709928422262555279360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-90506384735491384056083245397095826692068454682779981819688416659686523461035318219646905887680547049515232920233934665699590063307166982208348727039395494937089 : Int) * 750966339837 + (1 : Int) * 237387224333409655889662677623967368252893062538025422257794228551693788174113051727626312945654488842984665568511104771767054989136846134433969498955837886955520) * (33912460619058522269951811089138195464699008934003631751113461221670541167730435961089473277950641263283523652644443538823864998448120876347709928422262555279360 : Int) = (-12929483533596467864086815720485216927287884232231570688268704540218977782520867346098740824134960147228942209205474278616297500091215177632466040723073612651447 : Int) * 237387224333409655889662677623967368252893062538025422257794228551693788174113051727626312945654488842984665568511104771767054989136846134433969498955837886955520 * 750966339837 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P04LogY) * q11EdgeS001G038082P04LogP6) / ((1 : Rat) - (q11EdgeS001G038082P04LogY ^ 2))))) + ((q11EdgeS001G038082P04LogUp - q11EdgeS001G038082P04LogDown) / q11EdgeS001G038082P04LogDown)) = N3.frac (-12929483533596467864086815720485216927287884232231570688268704540218977782520867346098740824134960147228942209205474278616297500091215177632466040723073612651447) (33912460619058522269951811089138195464699008934003631751113461221670541167730435961089473277950641263283523652644443538823864998448120876347709928422262555279360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G038082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (33912460619058522269951811089138195464699008934003631751113461221670541167730435961089473277950641263283523652644443538823864998448120876347709928422262555279360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3234144269853450991625958546556300684423352139854777503119798776785902134678882213696429565234245420769073834671444276697527408451854789385577195017076736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12929483533596467864086815720485216927287884232231570688268704540218977782520867346098740824134960147228942209205474278616297500091215177632466040723073612651447 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 33912460619058522269951811089138195464699008934003631751113461221670541167730435961089473277950641263283523652644443538823864998448120876347709928422262555279360) * (3234144269853450991625958546556300684423352139854777503119798776785902134678882213696429565234245420769073834671444276697527408451854789385577195017076736000000000000000000000 : Int) = (3250424327307197244416304171063284099055850203271234315432932883862258494952980132021086448531654819531794623335241221740369468996919966751480855924518601744055449539248764921 : Int) * 33912460619058522269951811089138195464699008934003631751113461221670541167730435961089473277950641263283523652644443538823864998448120876347709928422262555279360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P04LogY) * q11EdgeS001G038082P04LogP6) / ((1 : Rat) - (q11EdgeS001G038082P04LogY ^ 2))))) + ((q11EdgeS001G038082P04LogUp - q11EdgeS001G038082P04LogDown) / q11EdgeS001G038082P04LogDown)) + ((q11EdgeS001G038082P04LogK : Rat) * L2.hi)) = N3.frac (3250424327307197244416304171063284099055850203271234315432932883862258494952980132021086448531654819531794623335241221740369468996919966751480855924518601744055449539248764921) (3234144269853450991625958546556300684423352139854777503119798776785902134678882213696429565234245420769073834671444276697527408451854789385577195017076736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22639009888974156941381709825894104790963464978983442521838591437501314942752175495875006956639717945383516842700109936882691859162983525699040365119537152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1105046355182 : Int) * 22639009888974156941381709825894104790963464978983442521838591437501314942752175495875006956639717945383516842700109936882691859162983525699040365119537152000000000000000000000 ≤ (22752970255860110483150339724015837065821089767137963630423276511799953307349917286747156711683612312101184742896392119909818761181013258298532794332056239166462913029365561393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19514663210728180376611308289201078704923793767853328048851905824537861152437714919397460899515549313443243456705494362401473450420948698117966626657681269252447695773492051968 rfl
  have hInt115 : (22752970255860110483150339724015837065821089767137963630423276511799953307349917286747156711683612312101184742896392119909818761181013258298532794332056239166462913029365561393 : Int) * 1099511627776 < ((1105046355182 : Int)+1) * 22639009888974156941381709825894104790963464978983442521838591437501314942752175495875006956639717945383516842700109936882691859162983525699040365119537152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3124346678245976564770401536693026086039671211130114472986685612963453790314460576477546057124168631940273385994615574481218408742034827581073738461855882747552304226507948031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P04LogY) * q11EdgeS001G038082P04LogP6) / ((1 : Rat) - (q11EdgeS001G038082P04LogY ^ 2))))) + ((q11EdgeS001G038082P04LogK : Rat) * L2.lo))) = N3.frac (1105046355182) 1099511627776 := root129_rdn_cert (1105046355182 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3234144269853450991625958546556300684423352139854777503119798776785902134678882213696429565234245420769073834671444276697527408451854789385577195017076736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1105046356897 : Int)-1) * 3234144269853450991625958546556300684423352139854777503119798776785902134678882213696429565234245420769073834671444276697527408451854789385577195017076736000000000000000000000 < (3250424327307197244416304171063284099055850203271234315432932883862258494952980132021086448531654819531794623335241221740369468996919966751480855924518601744055449539248764921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2616310898928230743774578584458825039727555875180160757291549457746732469960897036286556605923368982139758774096145667625944148775065156270009568323108398502838718486278045695 rfl
  have hInt119 : (3250424327307197244416304171063284099055850203271234315432932883862258494952980132021086448531654819531794623335241221740369468996919966751480855924518601744055449539248764921 : Int) * 1099511627776 ≤ (1105046356897 : Int) * 3234144269853450991625958546556300684423352139854777503119798776785902134678882213696429565234245420769073834671444276697527408451854789385577195017076736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617833370925220247851379962097475644695796264674616745828249319039169664717985177409872959310876438629315060575298609071583259676789633115567626693968337497161281513721954304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P04LogY) * q11EdgeS001G038082P04LogP6) / ((1 : Rat) - (q11EdgeS001G038082P04LogY ^ 2))))) + ((q11EdgeS001G038082P04LogUp - q11EdgeS001G038082P04LogDown) / q11EdgeS001G038082P04LogDown)) + ((q11EdgeS001G038082P04LogK : Rat) * L2.hi))) = N3.frac (1105046356897) 1099511627776 := root129_rup_cert (1105046356897 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G038082P04LogPositive.lo = N3.frac (552523177591) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G038082P04LogPositive.hi = N3.frac (1105046356897) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1105046355182 : Int) * 549755813888 = (552523177591 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P04LogY) * q11EdgeS001G038082P04LogP6) / ((1 : Rat) - (q11EdgeS001G038082P04LogY ^ 2))))) + ((q11EdgeS001G038082P04LogK : Rat) * L2.lo))) = q11EdgeS001G038082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1105046356897 : Int) * 1099511627776 = (1105046356897 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G038082P04LogY * q11EdgeS001G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P04LogY) * q11EdgeS001G038082P04LogP6) / ((1 : Rat) - (q11EdgeS001G038082P04LogY ^ 2))))) + ((q11EdgeS001G038082P04LogUp - q11EdgeS001G038082P04LogDown) / q11EdgeS001G038082P04LogDown)) + ((q11EdgeS001G038082P04LogK : Rat) * L2.hi))) = q11EdgeS001G038082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G038082P04LogValue : QI := ⟨((552523177591 : Rat) / 549755813888), ((1105046356897 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082P04LogValue_exact : logI q11EdgeS001G038082P04LogArgument = q11EdgeS001G038082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082P04LogArgument q11EdgeS001G038082P04LogK q11EdgeS001G038082P04LogPositive q11EdgeS001G038082P04LogValue q11EdgeS001G038082P04LogK_exact q11EdgeS001G038082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P04LogArgument = N3.frac (4299829967697572062424813114097246268345481) (1573876482921484851173882678244162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt7 : (0 : Int) * 1573876482921484851173882678244162025000000 < (4299829967697572062424813114097246268345481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4299829967697572062424813114097246268345480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P04LogPositive.lo = N3.frac (552523177591) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G038082P04LogPositive.hi = N3.frac (1105046356897) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G038082P04LogValue.lo = N3.frac (552523177591) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G038082P04LogValue.hi = N3.frac (1105046356897) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (552523177591 : Int) * 549755813888 = (552523177591 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G038082P04LogPositive.lo = q11EdgeS001G038082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1105046356897 : Int) * 1099511627776 = (1105046356897 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G038082P04LogPositive.hi = q11EdgeS001G038082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082P04AtanMagnitude : Rat := ((2066410985507312874691 : Rat) / 172556097175000000000)
def q11EdgeS001G038082P04AtanReduced : Rat := ((172556097175000000000 : Rat) / 2066410985507312874691)
def q11EdgeS001G038082P04AtanRatio : Rat := ((172556097175000000000 : Rat) / 2066410985507312874691)
def q11EdgeS001G038082P04AtanDown : Rat := ((45907478381 : Rat) / 549755813888)
def q11EdgeS001G038082P04AtanUp : Rat := ((91814956763 : Rat) / 1099511627776)
def q11EdgeS001G038082P04AtanIndex : Nat := 0
theorem q11EdgeS001G038082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082P04AtanArgument = q11EdgeS001G038082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082P04AtanArgument = N3.frac (2066410985507312874691) (172556097175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (0 : Int) * 172556097175000000000 ≤ (2066410985507312874691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2066410985507312874691 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082P04AtanMagnitude = N3.frac (2066410985507312874691) (172556097175000000000) := rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2066410985507312874691 : Int) * 172556097175000000000 = (2066410985507312874691 : Int) * 172556097175000000000 := rfl
  have hBridge11 : q11EdgeS001G038082P04AtanArgument = q11EdgeS001G038082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082P04AtanMagnitude = q11EdgeS001G038082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G038082P04AtanMagnitude = N3.frac (2066410985507312874691) (172556097175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (1 : Int) * 172556097175000000000 < (2066410985507312874691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893854888332312874690 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2066410985507312874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2066410985507312874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 172556097175000000000 * (2066410985507312874691 : Int) = (172556097175000000000 : Int) * 1 * (2066410985507312874691 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082P04AtanMagnitude) = N3.frac (172556097175000000000) (2066410985507312874691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082P04AtanReduced = N3.frac (172556097175000000000) (2066410985507312874691) := rfl
  have hInt14 : (2066410985507312874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2066410985507312874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (172556097175000000000 : Int) * 2066410985507312874691 = (172556097175000000000 : Int) * 2066410985507312874691 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082P04AtanMagnitude) = q11EdgeS001G038082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082P04AtanIndex_exact : atIdx q11EdgeS001G038082P04AtanReduced = q11EdgeS001G038082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G038082P04AtanReduced = N3.frac (172556097175000000000) (2066410985507312874691) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2066410985507312874691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2066410985507312874690 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (172556097175000000000 : Int) * 8 < (1 : Int) * 2066410985507312874691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685962208107312874690 rfl
  have hBridge13 : q11EdgeS001G038082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082P04AtanIndex]
theorem q11EdgeS001G038082P04AtanRatio_exact : (q11EdgeS001G038082P04AtanReduced - (q11EdgeS001G038082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082P04AtanReduced * ((q11EdgeS001G038082P04AtanIndex : Rat) / 4)) = q11EdgeS001G038082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G038082P04AtanReduced = N3.frac (172556097175000000000) (2066410985507312874691) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2066410985507312874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2066410985507312874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((172556097175000000000 : Int) * 1 - (0 : Int) * 2066410985507312874691) * (2066410985507312874691 : Int) = (172556097175000000000 : Int) * 2066410985507312874691 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082P04AtanReduced - ((q11EdgeS001G038082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (172556097175000000000) (2066410985507312874691) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2066410985507312874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172556097175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2066410985507312874691 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082P04AtanReduced * ((q11EdgeS001G038082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082P04AtanReduced * ((q11EdgeS001G038082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2066410985507312874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2066410985507312874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (172556097175000000000 : Int) * 1 * (2066410985507312874691 : Int) = (172556097175000000000 : Int) * 2066410985507312874691 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P04AtanReduced - ((q11EdgeS001G038082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P04AtanReduced * ((q11EdgeS001G038082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (172556097175000000000) (2066410985507312874691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082P04AtanRatio = N3.frac (172556097175000000000) (2066410985507312874691) := rfl
  have hInt35 : (2066410985507312874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2066410985507312874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (172556097175000000000 : Int) * 2066410985507312874691 = (172556097175000000000 : Int) * 2066410985507312874691 := rfl
  have hBridge38 : ((q11EdgeS001G038082P04AtanReduced - ((q11EdgeS001G038082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P04AtanReduced * ((q11EdgeS001G038082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082P04AtanDown_exact : rdn q11EdgeS001G038082P04AtanRatio = q11EdgeS001G038082P04AtanDown := by
  have hBridge1 : q11EdgeS001G038082P04AtanRatio = N3.frac (172556097175000000000) (2066410985507312874691) := rfl
  have hInt2 : 0 < (2066410985507312874691 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91814956762 : Int) * 2066410985507312874691 ≤ (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 682144908239910889458 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 < ((91814956762 : Int)+1) * 2066410985507312874691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1384266077267401985232 rfl
  have hBridge5 : (rdn q11EdgeS001G038082P04AtanRatio) = N3.frac (91814956762) 1099511627776 := root129_rdn_cert (91814956762 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91814956762 : Int) * 549755813888 = (45907478381 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082P04AtanRatio) = q11EdgeS001G038082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082P04AtanUp_exact : rup q11EdgeS001G038082P04AtanRatio = q11EdgeS001G038082P04AtanUp := by
  have hBridge1 : q11EdgeS001G038082P04AtanRatio = N3.frac (172556097175000000000) (2066410985507312874691) := rfl
  have hInt2 : 0 < (2066410985507312874691 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91814956763 : Int)-1) * 2066410985507312874691 < (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682144908239910889457 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 ≤ (91814956763 : Int) * 2066410985507312874691 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384266077267401985233 rfl
  have hBridge5 : (rup q11EdgeS001G038082P04AtanRatio) = N3.frac (91814956763) 1099511627776 := root129_rup_cert (91814956763 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P04AtanUp = N3.frac (91814956763) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91814956763 : Int) * 1099511627776 = (91814956763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082P04AtanRatio) = q11EdgeS001G038082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082P04AtanH0 : Rat := ((8717563560090068110609505251084534384683177661860225834141008383777239400195563695250079838126680330136989376374215337837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G038082P04AtanH1 : Rat := ((9596852634439479282690340232578084482993994043444100584258583627588479456674433497149433603884443 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G038082P04AtanH2 : Rat := ((19036863845063620576374377164709086439974851547792778346380783674516354717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G038082P04AtanH3 : Rat := ((8994275912987160737795728095894215954628312764719 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G038082P04AtanH4 : Rat := ((3305578534798512389011535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G038082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P04AtanP1 : Rat := ((2107496571301982381161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G038082P04AtanP2 : Rat := ((4441541798049611706689638356393667487707921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G038082P04AtanP3 : Rat := ((9360534110683998527931001726127328260128346213678597681660876281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G038082P04AtanP4 : Rat := ((19727293543821777741866751268293648085579817440297123115268507784114018131630206142241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G038082P04AtanP5 : Rat := ((41575203504672129904333623979535795510614812412486946564537819092993859741964501008905263737158225044721801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G038082P04AtanP6 : Rat := ((87619598837278675204243712753979246112674539524854312370423830991692188701385265737224380840514002975411263690865766180788390961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G038082P04AtanH6_exact : hsum (-q11EdgeS001G038082P04AtanDown ^ 2) 6 0 = q11EdgeS001G038082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge8 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (-2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082P04AtanH5_exact : hsum (-q11EdgeS001G038082P04AtanDown ^ 2) 5 1 = q11EdgeS001G038082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge8 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (-2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2107496571301982381161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH6)) = q11EdgeS001G038082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P04AtanDown ^ 2) 5 0 q11EdgeS001G038082P04AtanH6 q11EdgeS001G038082P04AtanH5 q11EdgeS001G038082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9170ee522e59af7a : q11EdgeS001G038082P04AtanH4 = N3.frac (3305578534798512389011535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanH4_exact : hsum (-q11EdgeS001G038082P04AtanDown ^ 2) 4 2 = q11EdgeS001G038082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge8 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (-2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P04AtanH4 = N3.frac (3305578534798512389011535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9170ee522e59af7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2107496571301982381161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2107496571301982381161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH5) = N3.frac (-2107496571301982381161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2107496571301982381161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3305578534798512389011535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH5)) = N3.frac (3305578534798512389011535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3305578534798512389011535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3305578534798512389011535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH5)) = q11EdgeS001G038082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P04AtanDown ^ 2) 4 1 q11EdgeS001G038082P04AtanH5 q11EdgeS001G038082P04AtanH4 q11EdgeS001G038082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a13e0302e92e1a50 : q11EdgeS001G038082P04AtanH3 = N3.frac (8994275912987160737795728095894215954628312764719) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanH3_exact : hsum (-q11EdgeS001G038082P04AtanDown ^ 2) 3 3 = q11EdgeS001G038082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge8 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (-2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P04AtanH3 = N3.frac (8994275912987160737795728095894215954628312764719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a13e0302e92e1a50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P04AtanH4 = N3.frac (3305578534798512389011535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9170ee522e59af7a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2107496571301982381161 : Int) * (3305578534798512389011535 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6966495428257295512795972362540747070395692135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH4) = N3.frac (-6966495428257295512795972362540747070395692135) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6966495428257295512795972362540747070395692135 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8994275912987160737795728095894215954628312764719 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH4)) = N3.frac (8994275912987160737795728095894215954628312764719) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8994275912987160737795728095894215954628312764719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8994275912987160737795728095894215954628312764719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH4)) = q11EdgeS001G038082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P04AtanDown ^ 2) 3 2 q11EdgeS001G038082P04AtanH4 q11EdgeS001G038082P04AtanH3 q11EdgeS001G038082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fd03162ad8c83386 : q11EdgeS001G038082P04AtanH2 = N3.frac (19036863845063620576374377164709086439974851547792778346380783674516354717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanH2_exact : hsum (-q11EdgeS001G038082P04AtanDown ^ 2) 2 4 = q11EdgeS001G038082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge8 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (-2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P04AtanH2 = N3.frac (19036863845063620576374377164709086439974851547792778346380783674516354717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fd03162ad8c83386
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P04AtanH3 = N3.frac (8994275912987160737795728095894215954628312764719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a13e0302e92e1a50
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2107496571301982381161 : Int) * (8994275912987160737795728095894215954628312764719 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-18955405647964448478953217104565622843924504612706636905946694771058759 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH3) = N3.frac (-18955405647964448478953217104565622843924504612706636905946694771058759) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-18955405647964448478953217104565622843924504612706636905946694771058759 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19036863845063620576374377164709086439974851547792778346380783674516354717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH3)) = N3.frac (19036863845063620576374377164709086439974851547792778346380783674516354717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19036863845063620576374377164709086439974851547792778346380783674516354717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19036863845063620576374377164709086439974851547792778346380783674516354717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH3)) = q11EdgeS001G038082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P04AtanDown ^ 2) 2 3 q11EdgeS001G038082P04AtanH3 q11EdgeS001G038082P04AtanH2 q11EdgeS001G038082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f797246954e975d2 : q11EdgeS001G038082P04AtanH1 = N3.frac (9596852634439479282690340232578084482993994043444100584258583627588479456674433497149433603884443) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanH1_exact : hsum (-q11EdgeS001G038082P04AtanDown ^ 2) 1 5 = q11EdgeS001G038082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge8 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (-2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P04AtanH1 = N3.frac (9596852634439479282690340232578084482993994043444100584258583627588479456674433497149433603884443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f797246954e975d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P04AtanH2 = N3.frac (19036863845063620576374377164709086439974851547792778346380783674516354717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fd03162ad8c83386
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2107496571301982381161 : Int) * (19036863845063620576374377164709086439974851547792778346380783674516354717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-40120125281814253115324105804074471561176750782203905150920501453175946749940859399477374286437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH2) = N3.frac (-40120125281814253115324105804074471561176750782203905150920501453175946749940859399477374286437) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-40120125281814253115324105804074471561176750782203905150920501453175946749940859399477374286437 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9596852634439479282690340232578084482993994043444100584258583627588479456674433497149433603884443 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH2)) = N3.frac (9596852634439479282690340232578084482993994043444100584258583627588479456674433497149433603884443) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9596852634439479282690340232578084482993994043444100584258583627588479456674433497149433603884443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9596852634439479282690340232578084482993994043444100584258583627588479456674433497149433603884443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH2)) = q11EdgeS001G038082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P04AtanDown ^ 2) 1 4 q11EdgeS001G038082P04AtanH2 q11EdgeS001G038082P04AtanH1 q11EdgeS001G038082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_03a108950f04a2e4 : q11EdgeS001G038082P04AtanH0 = N3.frac (8717563560090068110609505251084534384683177661860225834141008383777239400195563695250079838126680330136989376374215337837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanH0_exact : hsum (-q11EdgeS001G038082P04AtanDown ^ 2) 0 6 = q11EdgeS001G038082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge8 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (-2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P04AtanH0 = N3.frac (8717563560090068110609505251084534384683177661860225834141008383777239400195563695250079838126680330136989376374215337837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_03a108950f04a2e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P04AtanH1 = N3.frac (9596852634439479282690340232578084482993994043444100584258583627588479456674433497149433603884443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f797246954e975d2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2107496571301982381161 : Int) * (9596852634439479282690340232578084482993994043444100584258583627588479456674433497149433603884443 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-20225334022371599505494681523313412731305318758191618943205161548291859851657729937147846556598562368288446756224178323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH1) = N3.frac (-20225334022371599505494681523313412731305318758191618943205161548291859851657729937147846556598562368288446756224178323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-20225334022371599505494681523313412731305318758191618943205161548291859851657729937147846556598562368288446756224178323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8717563560090068110609505251084534384683177661860225834141008383777239400195563695250079838126680330136989376374215337837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH1)) = N3.frac (8717563560090068110609505251084534384683177661860225834141008383777239400195563695250079838126680330136989376374215337837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8717563560090068110609505251084534384683177661860225834141008383777239400195563695250079838126680330136989376374215337837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8717563560090068110609505251084534384683177661860225834141008383777239400195563695250079838126680330136989376374215337837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P04AtanDown ^ 2)) * q11EdgeS001G038082P04AtanH1)) = q11EdgeS001G038082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P04AtanDown ^ 2) 0 5 q11EdgeS001G038082P04AtanH1 q11EdgeS001G038082P04AtanH0 q11EdgeS001G038082P04AtanH1_exact hBridge33
theorem q11EdgeS001G038082P04AtanP0_exact : (q11EdgeS001G038082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G038082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0b3fa71588bdaec4 : q11EdgeS001G038082P04AtanP1 = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanP1_exact : (q11EdgeS001G038082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G038082P04AtanP1 = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0b3fa71588bdaec4
  have hBridge2 : q11EdgeS001G038082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge10 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2107496571301982381161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P04AtanP0 * (q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2107496571301982381161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2107496571301982381161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P04AtanP0 * (q11EdgeS001G038082P04AtanDown ^ 2)) = q11EdgeS001G038082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P04AtanDown ^ 2) 0 q11EdgeS001G038082P04AtanP0 q11EdgeS001G038082P04AtanP1 q11EdgeS001G038082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6588e13e71c8c815 : q11EdgeS001G038082P04AtanP2 = N3.frac (4441541798049611706689638356393667487707921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanP2_exact : (q11EdgeS001G038082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G038082P04AtanP2 = N3.frac (4441541798049611706689638356393667487707921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6588e13e71c8c815
  have hBridge2 : q11EdgeS001G038082P04AtanP1 = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0b3fa71588bdaec4
  have hBridge3 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge10 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2107496571301982381161 : Int) * (2107496571301982381161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4441541798049611706689638356393667487707921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P04AtanP1 * (q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (4441541798049611706689638356393667487707921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4441541798049611706689638356393667487707921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4441541798049611706689638356393667487707921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P04AtanP1 * (q11EdgeS001G038082P04AtanDown ^ 2)) = q11EdgeS001G038082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P04AtanDown ^ 2) 1 q11EdgeS001G038082P04AtanP1 q11EdgeS001G038082P04AtanP2 q11EdgeS001G038082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dbe2eeb7ec900846 : q11EdgeS001G038082P04AtanP3 = N3.frac (9360534110683998527931001726127328260128346213678597681660876281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanP3_exact : (q11EdgeS001G038082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G038082P04AtanP3 = N3.frac (9360534110683998527931001726127328260128346213678597681660876281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dbe2eeb7ec900846
  have hBridge2 : q11EdgeS001G038082P04AtanP2 = N3.frac (4441541798049611706689638356393667487707921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6588e13e71c8c815
  have hBridge3 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge10 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4441541798049611706689638356393667487707921 : Int) * (2107496571301982381161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9360534110683998527931001726127328260128346213678597681660876281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P04AtanP2 * (q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (9360534110683998527931001726127328260128346213678597681660876281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9360534110683998527931001726127328260128346213678597681660876281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9360534110683998527931001726127328260128346213678597681660876281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P04AtanP2 * (q11EdgeS001G038082P04AtanDown ^ 2)) = q11EdgeS001G038082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P04AtanDown ^ 2) 2 q11EdgeS001G038082P04AtanP2 q11EdgeS001G038082P04AtanP3 q11EdgeS001G038082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8580854b4583747f : q11EdgeS001G038082P04AtanP4 = N3.frac (19727293543821777741866751268293648085579817440297123115268507784114018131630206142241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanP4_exact : (q11EdgeS001G038082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G038082P04AtanP4 = N3.frac (19727293543821777741866751268293648085579817440297123115268507784114018131630206142241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8580854b4583747f
  have hBridge2 : q11EdgeS001G038082P04AtanP3 = N3.frac (9360534110683998527931001726127328260128346213678597681660876281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dbe2eeb7ec900846
  have hBridge3 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge10 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9360534110683998527931001726127328260128346213678597681660876281 : Int) * (2107496571301982381161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (19727293543821777741866751268293648085579817440297123115268507784114018131630206142241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P04AtanP3 * (q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (19727293543821777741866751268293648085579817440297123115268507784114018131630206142241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19727293543821777741866751268293648085579817440297123115268507784114018131630206142241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (19727293543821777741866751268293648085579817440297123115268507784114018131630206142241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P04AtanP3 * (q11EdgeS001G038082P04AtanDown ^ 2)) = q11EdgeS001G038082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P04AtanDown ^ 2) 3 q11EdgeS001G038082P04AtanP3 q11EdgeS001G038082P04AtanP4 q11EdgeS001G038082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ade591eea281f91 : q11EdgeS001G038082P04AtanP5 = N3.frac (41575203504672129904333623979535795510614812412486946564537819092993859741964501008905263737158225044721801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanP5_exact : (q11EdgeS001G038082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G038082P04AtanP5 = N3.frac (41575203504672129904333623979535795510614812412486946564537819092993859741964501008905263737158225044721801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9ade591eea281f91
  have hBridge2 : q11EdgeS001G038082P04AtanP4 = N3.frac (19727293543821777741866751268293648085579817440297123115268507784114018131630206142241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8580854b4583747f
  have hBridge3 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge10 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19727293543821777741866751268293648085579817440297123115268507784114018131630206142241 : Int) * (2107496571301982381161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (41575203504672129904333623979535795510614812412486946564537819092993859741964501008905263737158225044721801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P04AtanP4 * (q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (41575203504672129904333623979535795510614812412486946564537819092993859741964501008905263737158225044721801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41575203504672129904333623979535795510614812412486946564537819092993859741964501008905263737158225044721801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (41575203504672129904333623979535795510614812412486946564537819092993859741964501008905263737158225044721801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P04AtanP4 * (q11EdgeS001G038082P04AtanDown ^ 2)) = q11EdgeS001G038082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P04AtanDown ^ 2) 4 q11EdgeS001G038082P04AtanP4 q11EdgeS001G038082P04AtanP5 q11EdgeS001G038082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3fb1363af0dea895 : q11EdgeS001G038082P04AtanP6 = N3.frac (87619598837278675204243712753979246112674539524854312370423830991692188701385265737224380840514002975411263690865766180788390961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanP6_exact : (q11EdgeS001G038082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G038082P04AtanP6 = N3.frac (87619598837278675204243712753979246112674539524854312370423830991692188701385265737224380840514002975411263690865766180788390961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3fb1363af0dea895
  have hBridge2 : q11EdgeS001G038082P04AtanP5 = N3.frac (41575203504672129904333623979535795510614812412486946564537819092993859741964501008905263737158225044721801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9ade591eea281f91
  have hBridge3 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45907478381 : Int) * (45907478381 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2107496571301982381161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P04AtanDown ^ 2) = (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanDown) := pow_two q11EdgeS001G038082P04AtanDown
  have hBridge10 : (q11EdgeS001G038082P04AtanDown ^ 2) = N3.frac (2107496571301982381161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41575203504672129904333623979535795510614812412486946564537819092993859741964501008905263737158225044721801 : Int) * (2107496571301982381161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (87619598837278675204243712753979246112674539524854312370423830991692188701385265737224380840514002975411263690865766180788390961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P04AtanP5 * (q11EdgeS001G038082P04AtanDown ^ 2)) = N3.frac (87619598837278675204243712753979246112674539524854312370423830991692188701385265737224380840514002975411263690865766180788390961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87619598837278675204243712753979246112674539524854312370423830991692188701385265737224380840514002975411263690865766180788390961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (87619598837278675204243712753979246112674539524854312370423830991692188701385265737224380840514002975411263690865766180788390961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P04AtanP5 * (q11EdgeS001G038082P04AtanDown ^ 2)) = q11EdgeS001G038082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P04AtanDown ^ 2) 5 q11EdgeS001G038082P04AtanP5 q11EdgeS001G038082P04AtanP6 q11EdgeS001G038082P04AtanP5_exact hBridge19
def q11EdgeS001G038082P04AtanSeries : QI := ⟨((1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019 : Rat) / (45045 * 2 ^ 507)), ((1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G038082P04AtanShifted : QI := ⟨((1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019 : Rat) / (45045 * 2 ^ 507)), ((1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G038082P04AtanPositive : QI := ⟨((535472158413822281289050040588474336312796854888582285303419275291720028686203309193076363835112976345258648347539244716419220991286370926419432148878795558827604241507471 : Rat) / (859165191650390625 * 2 ^ 507)), ((535472158414150217471383239624673919082890790620591028554762143924931447192448347809525232612736735924732731431541335546051940882065247452953599580743213583067254919306097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G038082P04AtanValue : QI := ⟨((1635506393223 : Rat) / 1099511627776), ((1635506393225 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9f8bfc320d0f1a98 : q11EdgeS001G038082P04AtanSeries.lo = N3.frac (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e59450e9dad7a70e : q11EdgeS001G038082P04AtanSeries.hi = N3.frac (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanSeries_exact : atser q11EdgeS001G038082P04AtanRatio = q11EdgeS001G038082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082P04AtanRatio q11EdgeS001G038082P04AtanDown q11EdgeS001G038082P04AtanUp q11EdgeS001G038082P04AtanH0 q11EdgeS001G038082P04AtanP6 q11EdgeS001G038082P04AtanSeries
    q11EdgeS001G038082P04AtanDown_exact q11EdgeS001G038082P04AtanUp_exact q11EdgeS001G038082P04AtanH0_exact q11EdgeS001G038082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P04AtanDown = N3.frac (45907478381) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G038082P04AtanUp = N3.frac (91814956763) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082P04AtanH0 = N3.frac (8717563560090068110609505251084534384683177661860225834141008383777239400195563695250079838126680330136989376374215337837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_03a108950f04a2e4
  have hBridge7 : q11EdgeS001G038082P04AtanP6 = N3.frac (87619598837278675204243712753979246112674539524854312370423830991692188701385265737224380840514002975411263690865766180788390961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3fb1363af0dea895
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (45907478381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45907478381 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (45907478381 : Int) * (8717563560090068110609505251084534384683177661860225834141008383777239400195563695250079838126680330136989376374215337837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (400201360669828196200623379047269239068294116046230445724606034083793368884339247511801512557324556795061782564325962787590688801897 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanH0) = N3.frac (400201360669828196200623379047269239068294116046230445724606034083793368884339247511801512557324556795061782564325962787590688801897) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45907478381 : Int) * (87619598837278675204243712753979246112674539524854312370423830991692188701385265737224380840514002975411263690865766180788390961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4022394839374263518811139002708476212640284713326379357319852885058306943415416551583568290382007200521462262472310428117543995577883314141 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanP6) = N3.frac (4022394839374263518811139002708476212640284713326379357319852885058306943415416551583568290382007200521462262472310428117543995577883314141) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4022394839374263518811139002708476212640284713326379357319852885058306943415416551583568290382007200521462262472310428117543995577883314141 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4022394839374263518811139002708476212640284713326379357319852885058306943415416551583568290382007200521462262472310428117543995577883314141 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanP6) / (13 : Rat)) = N3.frac (4022394839374263518811139002708476212640284713326379357319852885058306943415416551583568290382007200521462262472310428117543995577883314141) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((400201360669828196200623379047269239068294116046230445724606034083793368884339247511801512557324556795061782564325962787590688801897 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4022394839374263518811139002708476212640284713326379357319852885058306943415416551583568290382007200521462262472310428117543995577883314141 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanH0) - ((q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanP6) / (13 : Rat))) = N3.frac (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((400201360669828196200623379047269239068294116046230445724606034083793368884339247511801512557324556795061782564325962787590688801897 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4022394839374263518811139002708476212640284713326379357319852885058306943415416551583568290382007200521462262472310428117543995577883314141 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1572394713365665023892347036836707711992134331416080163816934368755416631576531541962666788275697585388390071746802227267395812821478094814679023610634350149 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanH0) + ((q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanP6) / (13 : Rat))) = N3.frac (1572394713365665023892347036836707711992134331416080163816934368755416631576531541962666788275697585388390071746802227267395812821478094814679023610634350149) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((91814956763 : Int) * 549755813888 - (45907478381 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G038082P04AtanUp - q11EdgeS001G038082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1572394713365665023892347036836707711992134331416080163816934368755416631576531541962666788275697585388390071746802227267395812821478094814679023610634350149 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanH0) + ((q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P04AtanUp - q11EdgeS001G038082P04AtanDown)) = N3.frac (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082P04AtanSeries.lo = N3.frac (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f8bfc320d0f1a98
  have hBridge52 : q11EdgeS001G038082P04AtanSeries.hi = N3.frac (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e59450e9dad7a70e
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanH0) - ((q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanP6) / (13 : Rat))) = q11EdgeS001G038082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanH0) + ((q11EdgeS001G038082P04AtanDown * q11EdgeS001G038082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P04AtanUp - q11EdgeS001G038082P04AtanDown)) = q11EdgeS001G038082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aeb944390d9f47ba : q11EdgeS001G038082P04AtanShifted.lo = N3.frac (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c80933cf9bb746a : q11EdgeS001G038082P04AtanShifted.hi = N3.frac (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanShifted_exact : atanS q11EdgeS001G038082P04AtanReduced = q11EdgeS001G038082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082P04AtanReduced q11EdgeS001G038082P04AtanRatio q11EdgeS001G038082P04AtanIndex q11EdgeS001G038082P04AtanSeries q11EdgeS001G038082P04AtanShifted
    q11EdgeS001G038082P04AtanIndex_exact q11EdgeS001G038082P04AtanRatio_exact q11EdgeS001G038082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P04AtanSeries.lo = N3.frac (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f8bfc320d0f1a98
  have hBridge5 : q11EdgeS001G038082P04AtanSeries.hi = N3.frac (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e59450e9dad7a70e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082P04AtanSeries.lo) = N3.frac (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082P04AtanSeries.hi) = N3.frac (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082P04AtanShifted.lo = N3.frac (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aeb944390d9f47ba
  have hBridge17 : q11EdgeS001G038082P04AtanShifted.hi = N3.frac (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c80933cf9bb746a
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082P04AtanSeries.lo) = q11EdgeS001G038082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082P04AtanSeries.hi) = q11EdgeS001G038082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5f197781fb7e0d6c : q11EdgeS001G038082P04AtanPositive.lo = N3.frac (535472158413822281289050040588474336312796854888582285303419275291720028686203309193076363835112976345258648347539244716419220991286370926419432148878795558827604241507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64e73917cae36ec8 : q11EdgeS001G038082P04AtanPositive.hi = N3.frac (535472158414150217471383239624673919082890790620591028554762143924931447192448347809525232612736735924732731431541335546051940882065247452953599580743213583067254919306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G038082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P04AtanPositive_exact : atanP q11EdgeS001G038082P04AtanMagnitude = q11EdgeS001G038082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082P04AtanMagnitude q11EdgeS001G038082P04AtanReduced q11EdgeS001G038082P04AtanShifted q11EdgeS001G038082P04AtanPositive
    q11EdgeS001G038082P04AtanReduced_exact q11EdgeS001G038082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P04AtanMagnitude = N3.frac (2066410985507312874691) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (1 : Int) * 172556097175000000000 < (2066410985507312874691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893854888332312874690 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082P04AtanShifted.lo = N3.frac (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aeb944390d9f47ba
  have hBridge24 : q11EdgeS001G038082P04AtanShifted.hi = N3.frac (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c80933cf9bb746a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1572394713382830449118053075662706741193310256250363074380452877726418917373202058317053548817484595692649714793786407456893342280502198094033703885490531909 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (535472158413822281289050040588474336312796854888582285303419275291720028686203309193076363835112976345258648347539244716419220991286370926419432148878795558827604241507471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P04AtanShifted.hi) = N3.frac (535472158413822281289050040588474336312796854888582285303419275291720028686203309193076363835112976345258648347539244716419220991286370926419432148878795558827604241507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1572394713365637148696110173190522350798845561675926566643871016946470404996038087895548919438995111260137724436902613533916879710211240234789668879267353019 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (535472158414150217471383239624673919082890790620591028554762143924931447192448347809525232612736735924732731431541335546051940882065247452953599580743213583067254919306097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P04AtanShifted.lo) = N3.frac (535472158414150217471383239624673919082890790620591028554762143924931447192448347809525232612736735924732731431541335546051940882065247452953599580743213583067254919306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082P04AtanPositive.lo = N3.frac (535472158413822281289050040588474336312796854888582285303419275291720028686203309193076363835112976345258648347539244716419220991286370926419432148878795558827604241507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f197781fb7e0d6c
  have hBridge46 : q11EdgeS001G038082P04AtanPositive.hi = N3.frac (535472158414150217471383239624673919082890790620591028554762143924931447192448347809525232612736735924732731431541335546051940882065247452953599580743213583067254919306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64e73917cae36ec8
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (535472158413822281289050040588474336312796854888582285303419275291720028686203309193076363835112976345258648347539244716419220991286370926419432148878795558827604241507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (535472158413822281289050040588474336312796854888582285303419275291720028686203309193076363835112976345258648347539244716419220991286370926419432148878795558827604241507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P04AtanShifted.hi) = q11EdgeS001G038082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (535472158414150217471383239624673919082890790620591028554762143924931447192448347809525232612736735924732731431541335546051940882065247452953599580743213583067254919306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (535472158414150217471383239624673919082890790620591028554762143924931447192448347809525232612736735924732731431541335546051940882065247452953599580743213583067254919306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P04AtanShifted.lo) = q11EdgeS001G038082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082P04AtanValue_exact : atanI q11EdgeS001G038082P04AtanArgument = q11EdgeS001G038082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082P04AtanArgument q11EdgeS001G038082P04AtanMagnitude q11EdgeS001G038082P04AtanPositive q11EdgeS001G038082P04AtanValue
    q11EdgeS001G038082P04AtanMagnitude_exact q11EdgeS001G038082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P04AtanArgument = N3.frac (2066410985507312874691) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (0 : Int) * 172556097175000000000 ≤ (2066410985507312874691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2066410985507312874691 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P04AtanPositive.lo = N3.frac (535472158413822281289050040588474336312796854888582285303419275291720028686203309193076363835112976345258648347539244716419220991286370926419432148878795558827604241507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f197781fb7e0d6c
  have hBridge10 : q11EdgeS001G038082P04AtanPositive.hi = N3.frac (535472158414150217471383239624673919082890790620591028554762143924931447192448347809525232612736735924732731431541335546051940882065247452953599580743213583067254919306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64e73917cae36ec8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1635506393223 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (535472158413822281289050040588474336312796854888582285303419275291720028686203309193076363835112976345258648347539244716419220991286370926419432148878795558827604241507471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 273077654777196487435859266779830503460776038088121239486724992980021660161995522888886252884882163631809797879203724918476740654436165179751983788289105742201263275114496 rfl
  have hInt13 : (535472158413822281289050040588474336312796854888582285303419275291720028686203309193076363835112976345258648347539244716419220991286370926419432148878795558827604241507471 : Int) * 1099511627776 < ((1635506393223 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86907403652202219924355894093214427719884706452918441768828863650570006974353513548410869451105025720879876648447504082036421750616099297999929115186094257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G038082P04AtanPositive.lo) = N3.frac (1635506393223) 1099511627776 := root129_rdn_cert (1635506393223 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1635506393225 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (535472158414150217471383239624673919082890790620591028554762143924931447192448347809525232612736735924732731431541335546051940882065247452953599580743213583067254919306097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 273662241991620585972841706264812021407378692095133747022790192500882823721321124810512391069317303975325156028426639258499040415483189392171903251466047210190240871350271 rfl
  have hInt17 : (535472158414150217471383239624673919082890790620591028554762143924931447192448347809525232612736735924732731431541335546051940882065247452953599580743213583067254919306097 : Int) * 1099511627776 ≤ (1635506393225 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86322816437778121387373454608232909773282052445905934232763664129708843415027911626784731266669885377364518499224589742014121989569075085580009652009152789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G038082P04AtanPositive.hi) = N3.frac (1635506393225) 1099511627776 := root129_rup_cert (1635506393225 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082P04AtanValue.lo = N3.frac (1635506393223) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G038082P04AtanValue.hi = N3.frac (1635506393225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635506393223 : Int) * 1099511627776 = (1635506393223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082P04AtanPositive.lo) = q11EdgeS001G038082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635506393225 : Int) * 1099511627776 = (1635506393225 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082P04AtanPositive.hi) = q11EdgeS001G038082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082P04 : EV := ⟨⟨((-676012530809 : Rat) / 1099511627776), ((-676012529395 : Rat) / 1099511627776)⟩, ⟨((552523177591 : Rat) / 1099511627776), ((1105046356897 : Rat) / 2199023255552)⟩, ⟨((1635506393223 : Rat) / 1099511627776), ((1635506393225 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G038082P04AtU_exact : edge q11EdgeS001G038082P04U q11EdgeS001G038082Y = q11EdgeS001G038082P04 := by
  refine q11Edge082_exact q11EdgeS001G038082P04U q11EdgeS001G038082Y q11EdgeS001G038082P04LogArgument q11EdgeS001G038082P04AtanArgument q11EdgeS001G038082P04LogValue q11EdgeS001G038082P04AtanValue q11EdgeS001G038082P04
    q11EdgeS001G038082P04LogArgument_exact q11EdgeS001G038082P04AtanArgument_exact q11EdgeS001G038082P04LogValue_exact q11EdgeS001G038082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P04U = N3.frac (2066410985507312874691) (1254542340027424045000) := rfl
  have hBridge5 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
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
  have hInt17 : 0 < (1254542340027424045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254542340027424044999 rfl
  have hInt18 : (0 : Int) * 1254542340027424045000 ≤ (2066410985507312874691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2066410985507312874691 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082P04LogValue.lo = N3.frac (552523177591) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G038082P04LogValue.hi = N3.frac (1105046356897) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (552523177591 : Int) * (1099511627776 : Int) = (552523177591 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.lo) = N3.frac (552523177591) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1105046356897 : Int) * (2199023255552 : Int) = (1105046356897 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.hi) = N3.frac (1105046356897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082P04AtanValue.lo = N3.frac (1635506393223) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G038082P04AtanValue.hi = N3.frac (1635506393225) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((552523177591 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-546988450185 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.lo) - (1 : Rat)) = N3.frac (-546988450185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275876778079493018439630454784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2066410985507312874691 : Int) * (-546988450185 : Int) * (275876778079493018439630454784000 : Int) = (-226060588481580713062225440153567 : Int) * 1254542340027424045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.lo) - (1 : Rat))) = N3.frac (-226060588481580713062225440153567) (275876778079493018439630454784000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4310574657492078413119225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (1635506393223 : Int) * (4310574657492078413119225856 : Int) = (881926875372880467015703125 : Int) * 250908468005484809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082P04AtanValue.lo) = N3.frac (881926875372880467015703125) (4310574657492078413119225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275876778079493018439630454784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4310574657492078413119225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275876778079493018439630454784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-226060588481580713062225440153567 : Int) * 4310574657492078413119225856 + (881926875372880467015703125 : Int) * 275876778079493018439630454784000) * (275876778079493018439630454784000 : Int) = (-169617268457716363173220440153567 : Int) * 275876778079493018439630454784000 * 4310574657492078413119225856 := rfl
  have hBridge57 : ((q11EdgeS001G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P04AtanValue.lo)) = N3.frac (-169617268457716363173220440153567) (275876778079493018439630454784000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1105046356897 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1093976898655 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1093976898655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (551753556158986036879260909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2066410985507312874691 : Int) * (-1093976898655 : Int) * (551753556158986036879260909568000 : Int) = (-452121176254382458095442564288121 : Int) * 1254542340027424045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.hi) - (1 : Rat))) = N3.frac (-452121176254382458095442564288121) (551753556158986036879260909568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4310574657492078413119225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (1635506393225 : Int) * (4310574657492078413119225856 : Int) = (881926875373958942623046875 : Int) * 250908468005484809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082P04AtanValue.hi) = N3.frac (881926875373958942623046875) (4310574657492078413119225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (551753556158986036879260909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4310574657492078413119225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (551753556158986036879260909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-452121176254382458095442564288121 : Int) * 4310574657492078413119225856 + (881926875373958942623046875 : Int) * 551753556158986036879260909568000) * (551753556158986036879260909568000 : Int) = (-339234536206515713439692564288121 : Int) * 551753556158986036879260909568000 * 4310574657492078413119225856 := rfl
  have hBridge77 : ((q11EdgeS001G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P04AtanValue.hi)) = N3.frac (-339234536206515713439692564288121) (551753556158986036879260909568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275876778079493018439630454784000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-676012530809 : Int) * 275876778079493018439630454784000 ≤ (-169617268457716363173220440153567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88430478722701115919837857579008 rfl
  have hInt80 : (-169617268457716363173220440153567 : Int) * 1099511627776 < ((-676012530809 : Int)+1) * 275876778079493018439630454784000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187446299356791902519792597204991 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P04AtanValue.lo))) = N3.frac (-676012530809) 1099511627776 := root129_rdn_cert (-676012530809 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (551753556158986036879260909568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-676012529395 : Int)-1) * 551753556158986036879260909568000 < (-339234536206515713439692564288121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11584923996574362655850290479103 rfl
  have hInt84 : (-339234536206515713439692564288121 : Int) * 1099511627776 ≤ (-676012529395 : Int) * 551753556158986036879260909568000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540168632162411674223410619088896 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P04AtanValue.hi))) = N3.frac (-676012529395) 1099511627776 := root129_rup_cert (-676012529395 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082P04.g.lo = N3.frac (-676012530809) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-676012530809 : Int) * 1099511627776 = (-676012530809 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P04AtanValue.lo))) = q11EdgeS001G038082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082P04.g.hi = N3.frac (-676012529395) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-676012529395 : Int) * 1099511627776 = (-676012529395 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P04AtanValue.hi))) = q11EdgeS001G038082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082P04.l.lo = N3.frac (552523177591) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (552523177591 : Int) * 1099511627776 = (552523177591 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.lo) = q11EdgeS001G038082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082P04.l.hi = N3.frac (1105046356897) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1105046356897 : Int) * 2199023255552 = (1105046356897 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P04LogValue.hi) = q11EdgeS001G038082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082P04.a.lo = N3.frac (1635506393223) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1635506393223 : Int) * 1099511627776 = (1635506393223 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G038082P04AtanValue.lo = q11EdgeS001G038082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082P04.a.hi = N3.frac (1635506393225) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1635506393225 : Int) * 1099511627776 = (1635506393225 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G038082P04AtanValue.hi = q11EdgeS001G038082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082P04_exact : edge (q11EdgeS001G038082X - pinnedEdge 4) q11EdgeS001G038082Y = q11EdgeS001G038082P04 := by
  rw [q11EdgeS001G038082P04U_exact]
  exact q11EdgeS001G038082P04AtU_exact

end Li2Lean.P0.Q11Data
end
