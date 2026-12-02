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
def q11EdgeS001G038082E0U : Rat := ((3007317740527880908441 : Rat) / 1254542340027424045000)
def q11EdgeS001G038082E0LogArgument : Rat := ((9073735599165986884383153340176495425050481 : Rat) / 1573876482921484851173882678244162025000000)
def q11EdgeS001G038082E0AtanArgument : Rat := ((3007317740527880908441 : Rat) / 172556097175000000000)
theorem q11EdgeS001G038082E0U_exact : q11EdgeS001G038082X = q11EdgeS001G038082E0U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082E0U = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007317740527880908441 : Int) * 1254542340027424045000 = (3007317740527880908441 : Int) * 1254542340027424045000 := rfl
  have hBridge6 : q11EdgeS001G038082X = q11EdgeS001G038082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G038082E0LogArgument_exact : q11EdgeS001G038082E0U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082E0LogArgument := by
  have hBridge1 : q11EdgeS001G038082E0U = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hInt2 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007317740527880908441 : Int) * (3007317740527880908441 : Int) * (1573876482921484851173882678244162025000000 : Int) = (9043959992493718841402528340176495425050481 : Int) * 1254542340027424045000 * 1254542340027424045000 := rfl
  have hBridge6 : (q11EdgeS001G038082E0U * q11EdgeS001G038082E0U) = N3.frac (9043959992493718841402528340176495425050481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0U ^ 2) = (q11EdgeS001G038082E0U * q11EdgeS001G038082E0U) := pow_two q11EdgeS001G038082E0U
  have hBridge8 : (q11EdgeS001G038082E0U ^ 2) = N3.frac (9043959992493718841402528340176495425050481) (1573876482921484851173882678244162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9043959992493718841402528340176495425050481 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 1573876482921484851173882678244162025000000) * (1573876482921484851173882678244162025000000 : Int) = (9073735599165986884383153340176495425050481 : Int) * 1573876482921484851173882678244162025000000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082E0U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (9073735599165986884383153340176495425050481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082E0LogArgument = N3.frac (9073735599165986884383153340176495425050481) (1573876482921484851173882678244162025000000) := rfl
  have hInt23 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9073735599165986884383153340176495425050481 : Int) * 1573876482921484851173882678244162025000000 = (9073735599165986884383153340176495425050481 : Int) * 1573876482921484851173882678244162025000000 := rfl
  have hBridge26 : ((q11EdgeS001G038082E0U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082E0AtanArgument_exact : q11EdgeS001G038082E0U / q11EdgeS001G038082Y = q11EdgeS001G038082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G038082E0U = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007317740527880908441 : Int) * 250908468005484809 * (172556097175000000000 : Int) = (3007317740527880908441 : Int) * 1254542340027424045000 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082E0U / q11EdgeS001G038082Y) = N3.frac (3007317740527880908441) (172556097175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082E0AtanArgument = N3.frac (3007317740527880908441) (172556097175000000000) := rfl
  have hInt10 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007317740527880908441 : Int) * 172556097175000000000 = (3007317740527880908441 : Int) * 172556097175000000000 := rfl
  have hBridge13 : (q11EdgeS001G038082E0U / q11EdgeS001G038082Y) = q11EdgeS001G038082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082E0LogK : Int := 3
def q11EdgeS001G038082E0LogDown : Rat := ((396182527143 : Rat) / 549755813888)
def q11EdgeS001G038082E0LogUp : Rat := ((792365054287 : Rat) / 1099511627776)
def q11EdgeS001G038082E0LogY : Rat := ((-153573286745 : Rat) / 945938341031)
theorem q11EdgeS001G038082E0LogK_exact : logRed q11EdgeS001G038082E0LogArgument = q11EdgeS001G038082E0LogK := by
  have hBridge1 : q11EdgeS001G038082E0LogArgument = N3.frac (9073735599165986884383153340176495425050481) (1573876482921484851173882678244162025000000) := rfl
  have hInt2 : (1573876482921484851173882678244162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (599069640043503942196874495867210933947921 : Int) * 9073735599165986884383153340176495425050481 + (-3453765005213225621011283027313233830082962 : Int) * 1573876482921484851173882678244162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082E0LogArgument.num = (9073735599165986884383153340176495425050481 : Int) ∧ q11EdgeS001G038082E0LogArgument.den = (1573876482921484851173882678244162025000000 : Nat) := N3.canonical hInt2 (599069640043503942196874495867210933947921) (-3453765005213225621011283027313233830082962) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9073735599165986884383153340176495425050481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9073735599165986884383153340176495425050481 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9073735599165986884383153340176495425050481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1573876482921484851173882678244162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573876482921484851173882678244162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573876482921484851173882678244162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6295505931685939404695530712976648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9073735599165986884383153340176495425050481 : Int) * 1 * (6295505931685939404695530712976648100000000 : Int) = (9073735599165986884383153340176495425050481 : Int) * 1573876482921484851173882678244162025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082E0LogArgument / pow2z (2 : Int)) = N3.frac (9073735599165986884383153340176495425050481) (6295505931685939404695530712976648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6295505931685939404695530712976648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295505931685939404695530712976648099999999 rfl
  have hInt41 : (4 : Int) * 6295505931685939404695530712976648100000000 < (9073735599165986884383153340176495425050481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2039183070754203034367337168622893875151442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G038082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G038082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9073735599165986884383153340176495425050481 : Int) - (Nat.log2 1573876482921484851173882678244162025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G038082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G038082E0LogDown_exact : rdn (q11EdgeS001G038082E0LogArgument / pow2z q11EdgeS001G038082E0LogK) = q11EdgeS001G038082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G038082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G038082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E0LogArgument = N3.frac (9073735599165986884383153340176495425050481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12591011863371878809391061425953296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9073735599165986884383153340176495425050481 : Int) * 1 * (12591011863371878809391061425953296200000000 : Int) = (9073735599165986884383153340176495425050481 : Int) * 1573876482921484851173882678244162025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E0LogArgument / pow2z q11EdgeS001G038082E0LogK) = N3.frac (9073735599165986884383153340176495425050481) (12591011863371878809391061425953296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12591011863371878809391061425953296200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792365054286 : Int) * 12591011863371878809391061425953296200000000 ≤ (9073735599165986884383153340176495425050481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11704139452626209350625831118633858081760256 rfl
  have hInt18 : (9073735599165986884383153340176495425050481 : Int) * 1099511627776 < ((792365054286 : Int)+1) * 12591011863371878809391061425953296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 886872410745669458765230307319438118239743 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082E0LogArgument / pow2z q11EdgeS001G038082E0LogK)) = N3.frac (792365054286) 1099511627776 := root129_rdn_cert (792365054286 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082E0LogDown = N3.frac (396182527143) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792365054286 : Int) * 549755813888 = (396182527143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082E0LogArgument / pow2z q11EdgeS001G038082E0LogK)) = q11EdgeS001G038082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082E0LogUp_exact : rup (q11EdgeS001G038082E0LogArgument / pow2z q11EdgeS001G038082E0LogK) = q11EdgeS001G038082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G038082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G038082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E0LogArgument = N3.frac (9073735599165986884383153340176495425050481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12591011863371878809391061425953296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9073735599165986884383153340176495425050481 : Int) * 1 * (12591011863371878809391061425953296200000000 : Int) = (9073735599165986884383153340176495425050481 : Int) * 1573876482921484851173882678244162025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E0LogArgument / pow2z q11EdgeS001G038082E0LogK) = N3.frac (9073735599165986884383153340176495425050481) (12591011863371878809391061425953296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12591011863371878809391061425953296200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792365054287 : Int)-1) * 12591011863371878809391061425953296200000000 < (9073735599165986884383153340176495425050481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11704139452626209350625831118633858081760255 rfl
  have hInt18 : (9073735599165986884383153340176495425050481 : Int) * 1099511627776 ≤ (792365054287 : Int) * 12591011863371878809391061425953296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 886872410745669458765230307319438118239744 rfl
  have hBridge19 : (rup (q11EdgeS001G038082E0LogArgument / pow2z q11EdgeS001G038082E0LogK)) = N3.frac (792365054287) 1099511627776 := root129_rup_cert (792365054287 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082E0LogUp = N3.frac (792365054287) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792365054287 : Int) * 1099511627776 = (792365054287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082E0LogArgument / pow2z q11EdgeS001G038082E0LogK)) = q11EdgeS001G038082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082E0LogY_exact : logCoordinate q11EdgeS001G038082E0LogDown = q11EdgeS001G038082E0LogY := by
  have hBridge1 : q11EdgeS001G038082E0LogDown = N3.frac (396182527143) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((396182527143 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-153573286745 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082E0LogDown - (1 : Rat)) = N3.frac (-153573286745) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((396182527143 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (945938341031 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082E0LogDown + (1 : Rat)) = N3.frac (945938341031) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-153573286745 : Int) * 549755813888 * (945938341031 : Int) = (-153573286745 : Int) * 549755813888 * (945938341031 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082E0LogDown - (1 : Rat)) / (q11EdgeS001G038082E0LogDown + (1 : Rat))) = N3.frac (-153573286745) (945938341031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082E0LogDown = ((q11EdgeS001G038082E0LogDown - (1 : Rat)) / (q11EdgeS001G038082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082E0LogDown = N3.frac (-153573286745) (945938341031) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt23 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-153573286745 : Int) * 945938341031 = (-153573286745 : Int) * 945938341031 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082E0LogDown = q11EdgeS001G038082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082E0LogH0 : Rat := ((401071195617497492947111672934939705645281023358346984017269197912006125495572328787917783668152853632633843587992413767868 : Rat) / 397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093)
def q11EdgeS001G038082E0LogH1 : Rat := ((150473138817507008218757386066238499320975006421197228133284598209090307407295996073104490137627911 : Rat) / 444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613)
def q11EdgeS001G038082E0LogH2 : Rat := ((506032751309134320784653862317023998198686084111432776027434207939583763808 : Rat) / 2482448294265910937677411641621932236476731137557781377225293532193003144665)
def q11EdgeS001G038082E0LogH3 : Rat := ((80925943034451455796081522777546752566238742308879 : Rat) / 554861446434295315168598388208210782582170696332053)
def q11EdgeS001G038082E0LogH4 : Rat := ((10055055584972242973827796 : Rat) / 88585135158215565356153139)
def q11EdgeS001G038082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082E0LogP1 : Rat := ((23584754401661992695025 : Rat) / 894799345032480458142961)
def q11EdgeS001G038082E0LogP2 : Rat := ((556240640186714739056279673438316462659750625 : Rat) / 800665867870556010344297818482266641532713847521)
def q11EdgeS001G038082E0LogP3 : Rat := ((13118798887026905144168793224119933200914863741746203720838178140625 : Rat) / 716435294160436057049758049530139173586358192657368362835582548973449681)
def q11EdgeS001G038082E0LogP4 : Rat := ((309403649795326251935058396925494909502039963272960711074060022311647813939848387187890625 : Rat) / 641065831972910655346624129829206459673730677405901663533644522594973135356061737262627237845441)
def q11EdgeS001G038082E0LogP5 : Rat := ((7297209091400606525534782608248192365442798291553012410826345828987651329918567765801045428949802020888681640625 : Rat) / 573625286572062624069958613415786682675535943660481595316525653587979442032709814810921778109463559025442309441600090801)
def q11EdgeS001G038082E0LogP6 : Rat := ((172102884238258365119753002064218186009383356978544298299546924215464708240554647157430761559895503111705964850066658845421582275390625 : Rat) / 513279530718750543427028090089656860922247459127492186661314155264318422149666950402282100677175481507688555675394496725752478547138657439001761)
theorem q11EdgeS001G038082E0LogH6_exact : hsum (q11EdgeS001G038082E0LogY ^ 2) 6 0 = q11EdgeS001G038082E0LogH6 := by
  have hBridge1 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt2 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge6 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge8 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082E0LogH5_exact : hsum (q11EdgeS001G038082E0LogY ^ 2) 5 1 = q11EdgeS001G038082E0LogH5 := by
  have hBridge1 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt2 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge6 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge8 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23584754401661992695025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 894799345032480458142961 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH6)) = q11EdgeS001G038082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082E0LogY ^ 2) 5 0 q11EdgeS001G038082E0LogH6 q11EdgeS001G038082E0LogH5 q11EdgeS001G038082E0LogH6_exact hBridge32
theorem q11EdgeS001G038082E0LogH4_exact : hsum (q11EdgeS001G038082E0LogY ^ 2) 4 2 = q11EdgeS001G038082E0LogH4 := by
  have hBridge1 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt2 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge6 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge8 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E0LogH4 = N3.frac (10055055584972242973827796) (88585135158215565356153139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9842792795357285039572571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23584754401661992695025 : Int) * (1 : Int) * (9842792795357285039572571 : Int) = (23584754401661992695025 : Int) * 894799345032480458142961 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH5) = N3.frac (23584754401661992695025) (9842792795357285039572571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9842792795357285039572571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88585135158215565356153139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9842792795357285039572571 + (23584754401661992695025 : Int) * 9) * (88585135158215565356153139 : Int) = (10055055584972242973827796 : Int) * 9 * 9842792795357285039572571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH5)) = N3.frac (10055055584972242973827796) (88585135158215565356153139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88585135158215565356153139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88585135158215565356153139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10055055584972242973827796 : Int) * 88585135158215565356153139 = (10055055584972242973827796 : Int) * 88585135158215565356153139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH5)) = q11EdgeS001G038082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082E0LogY ^ 2) 4 1 q11EdgeS001G038082E0LogH5 q11EdgeS001G038082E0LogH4 q11EdgeS001G038082E0LogH5_exact hBridge32
theorem q11EdgeS001G038082E0LogH3_exact : hsum (q11EdgeS001G038082E0LogY ^ 2) 3 3 = q11EdgeS001G038082E0LogH3 := by
  have hBridge1 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt2 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge6 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge8 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E0LogH3 = N3.frac (80925943034451455796081522777546752566238742308879) (554861446434295315168598388208210782582170696332053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082E0LogH4 = N3.frac (10055055584972242973827796) (88585135158215565356153139) := rfl
  have hInt19 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88585135158215565356153139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79265920919185045024085484029744397511738670904579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23584754401661992695025 : Int) * (10055055584972242973827796 : Int) * (79265920919185045024085484029744397511738670904579 : Int) = (237146016466630110285148392543193579214295914900 : Int) * 894799345032480458142961 * 88585135158215565356153139 := rfl
  have hBridge23 : ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH4) = N3.frac (237146016466630110285148392543193579214295914900) (79265920919185045024085484029744397511738670904579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79265920919185045024085484029744397511738670904579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (554861446434295315168598388208210782582170696332053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79265920919185045024085484029744397511738670904579 + (237146016466630110285148392543193579214295914900 : Int) * 7) * (554861446434295315168598388208210782582170696332053 : Int) = (80925943034451455796081522777546752566238742308879 : Int) * 7 * 79265920919185045024085484029744397511738670904579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH4)) = N3.frac (80925943034451455796081522777546752566238742308879) (554861446434295315168598388208210782582170696332053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (554861446434295315168598388208210782582170696332053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (554861446434295315168598388208210782582170696332053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80925943034451455796081522777546752566238742308879 : Int) * 554861446434295315168598388208210782582170696332053 = (80925943034451455796081522777546752566238742308879 : Int) * 554861446434295315168598388208210782582170696332053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH4)) = q11EdgeS001G038082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082E0LogY ^ 2) 3 2 q11EdgeS001G038082E0LogH4 q11EdgeS001G038082E0LogH3 q11EdgeS001G038082E0LogH4_exact hBridge32
theorem q11EdgeS001G038082E0LogH2_exact : hsum (q11EdgeS001G038082E0LogY ^ 2) 2 4 = q11EdgeS001G038082E0LogH2 := by
  have hBridge1 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt2 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge6 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge8 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E0LogH2 = N3.frac (506032751309134320784653862317023998198686084111432776027434207939583763808) (2482448294265910937677411641621932236476731137557781377225293532193003144665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082E0LogH3 = N3.frac (80925943034451455796081522777546752566238742308879) (554861446434295315168598388208210782582170696332053) := rfl
  have hInt19 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (554861446434295315168598388208210782582170696332053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (496489658853182187535482328324386447295346227511556275445058706438600628933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23584754401661992695025 : Int) * (80925943034451455796081522777546752566238742308879 : Int) * (496489658853182187535482328324386447295346227511556275445058706438600628933 : Int) = (1908618491190426649834306798527510180667971319975300116475100300196626975 : Int) * 894799345032480458142961 * 554861446434295315168598388208210782582170696332053 := rfl
  have hBridge23 : ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH3) = N3.frac (1908618491190426649834306798527510180667971319975300116475100300196626975) (496489658853182187535482328324386447295346227511556275445058706438600628933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (496489658853182187535482328324386447295346227511556275445058706438600628933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2482448294265910937677411641621932236476731137557781377225293532193003144665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 496489658853182187535482328324386447295346227511556275445058706438600628933 + (1908618491190426649834306798527510180667971319975300116475100300196626975 : Int) * 5) * (2482448294265910937677411641621932236476731137557781377225293532193003144665 : Int) = (506032751309134320784653862317023998198686084111432776027434207939583763808 : Int) * 5 * 496489658853182187535482328324386447295346227511556275445058706438600628933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH3)) = N3.frac (506032751309134320784653862317023998198686084111432776027434207939583763808) (2482448294265910937677411641621932236476731137557781377225293532193003144665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2482448294265910937677411641621932236476731137557781377225293532193003144665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2482448294265910937677411641621932236476731137557781377225293532193003144665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (506032751309134320784653862317023998198686084111432776027434207939583763808 : Int) * 2482448294265910937677411641621932236476731137557781377225293532193003144665 = (506032751309134320784653862317023998198686084111432776027434207939583763808 : Int) * 2482448294265910937677411641621932236476731137557781377225293532193003144665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH3)) = q11EdgeS001G038082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082E0LogY ^ 2) 2 3 q11EdgeS001G038082E0LogH3 q11EdgeS001G038082E0LogH2 q11EdgeS001G038082E0LogH3_exact hBridge32
theorem q11EdgeS001G038082E0LogH1_exact : hsum (q11EdgeS001G038082E0LogY ^ 2) 1 5 = q11EdgeS001G038082E0LogH1 := by
  have hBridge1 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt2 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge6 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge8 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E0LogH1 = N3.frac (150473138817507008218757386066238499320975006421197228133284598209090307407295996073104490137627911) (444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082E0LogH2 = N3.frac (506032751309134320784653862317023998198686084111432776027434207939583763808) (2482448294265910937677411641621932236476731137557781377225293532193003144665) := rfl
  have hInt19 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2482448294265910937677411641621932236476731137557781377225293532193003144665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23584754401661992695025 : Int) * (506032751309134320784653862317023998198686084111432776027434207939583763808 : Int) * (444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 : Int) = (2386931631764646833687212075691807136343219940433943857012713489651513140045734765437598195331040 : Int) * 894799345032480458142961 * 2482448294265910937677411641621932236476731137557781377225293532193003144665 := rfl
  have hBridge23 : ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH2) = N3.frac (2386931631764646833687212075691807136343219940433943857012713489651513140045734765437598195331040) (444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 + (2386931631764646833687212075691807136343219940433943857012713489651513140045734765437598195331040 : Int) * 3) * (444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 : Int) = (150473138817507008218757386066238499320975006421197228133284598209090307407295996073104490137627911 : Int) * 3 * 444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH2)) = N3.frac (150473138817507008218757386066238499320975006421197228133284598209090307407295996073104490137627911) (444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150473138817507008218757386066238499320975006421197228133284598209090307407295996073104490137627911 : Int) * 444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 = (150473138817507008218757386066238499320975006421197228133284598209090307407295996073104490137627911 : Int) * 444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH2)) = q11EdgeS001G038082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082E0LogY ^ 2) 1 4 q11EdgeS001G038082E0LogH2 q11EdgeS001G038082E0LogH1 q11EdgeS001G038082E0LogH2_exact hBridge32
theorem q11EdgeS001G038082E0LogH0_exact : hsum (q11EdgeS001G038082E0LogY ^ 2) 0 6 = q11EdgeS001G038082E0LogH0 := by
  have hBridge1 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt2 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge6 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge8 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E0LogH0 = N3.frac (401071195617497492947111672934939705645281023358346984017269197912006125495572328787917783668152853632633843587992413767868) (397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082E0LogH1 = N3.frac (150473138817507008218757386066238499320975006421197228133284598209090307407295996073104490137627911) (444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613) := rfl
  have hInt19 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23584754401661992695025 : Int) * (150473138817507008218757386066238499320975006421197228133284598209090307407295996073104490137627911 : Int) * (397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 : Int) = (3548872023058094466630353837799534551134614401633238462916919975536372166904427123948991438294607228002323144963550842775 : Int) * 894799345032480458142961 * 444258621557227084155210521971640076553895359442289852828815654158316382801750783923000675826890613 := rfl
  have hBridge23 : ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH1) = N3.frac (3548872023058094466630353837799534551134614401633238462916919975536372166904427123948991438294607228002323144963550842775) (397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 + (3548872023058094466630353837799534551134614401633238462916919975536372166904427123948991438294607228002323144963550842775 : Int) * 1) * (397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 : Int) = (401071195617497492947111672934939705645281023358346984017269197912006125495572328787917783668152853632633843587992413767868 : Int) * 1 * 397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH1)) = N3.frac (401071195617497492947111672934939705645281023358346984017269197912006125495572328787917783668152853632633843587992413767868) (397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (401071195617497492947111672934939705645281023358346984017269197912006125495572328787917783668152853632633843587992413767868 : Int) * 397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 = (401071195617497492947111672934939705645281023358346984017269197912006125495572328787917783668152853632633843587992413767868 : Int) * 397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082E0LogY ^ 2) * q11EdgeS001G038082E0LogH1)) = q11EdgeS001G038082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082E0LogY ^ 2) 0 5 q11EdgeS001G038082E0LogH1 q11EdgeS001G038082E0LogH0 q11EdgeS001G038082E0LogH1_exact hBridge32
theorem q11EdgeS001G038082E0LogP0_exact : (q11EdgeS001G038082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082E0LogP0 := by
  have hBridge1 : q11EdgeS001G038082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082E0LogP1_exact : (q11EdgeS001G038082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082E0LogP1 := by
  have hBridge1 : q11EdgeS001G038082E0LogP1 = N3.frac (23584754401661992695025) (894799345032480458142961) := rfl
  have hBridge2 : q11EdgeS001G038082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt4 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge8 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge10 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23584754401661992695025 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 1 * 894799345032480458142961 := rfl
  have hBridge15 : (q11EdgeS001G038082E0LogP0 * (q11EdgeS001G038082E0LogY ^ 2)) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23584754401661992695025 : Int) * 894799345032480458142961 = (23584754401661992695025 : Int) * 894799345032480458142961 := rfl
  have hBridge19 : (q11EdgeS001G038082E0LogP0 * (q11EdgeS001G038082E0LogY ^ 2)) = q11EdgeS001G038082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E0LogY ^ 2) 0 q11EdgeS001G038082E0LogP0 q11EdgeS001G038082E0LogP1 q11EdgeS001G038082E0LogP0_exact hBridge19
theorem q11EdgeS001G038082E0LogP2_exact : (q11EdgeS001G038082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082E0LogP2 := by
  have hBridge1 : q11EdgeS001G038082E0LogP2 = N3.frac (556240640186714739056279673438316462659750625) (800665867870556010344297818482266641532713847521) := rfl
  have hBridge2 : q11EdgeS001G038082E0LogP1 = N3.frac (23584754401661992695025) (894799345032480458142961) := rfl
  have hBridge3 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt4 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge8 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge10 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge9.trans hBridge8
  have hInt11 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (800665867870556010344297818482266641532713847521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23584754401661992695025 : Int) * (23584754401661992695025 : Int) * (800665867870556010344297818482266641532713847521 : Int) = (556240640186714739056279673438316462659750625 : Int) * 894799345032480458142961 * 894799345032480458142961 := rfl
  have hBridge15 : (q11EdgeS001G038082E0LogP1 * (q11EdgeS001G038082E0LogY ^ 2)) = N3.frac (556240640186714739056279673438316462659750625) (800665867870556010344297818482266641532713847521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (800665867870556010344297818482266641532713847521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (800665867870556010344297818482266641532713847521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (556240640186714739056279673438316462659750625 : Int) * 800665867870556010344297818482266641532713847521 = (556240640186714739056279673438316462659750625 : Int) * 800665867870556010344297818482266641532713847521 := rfl
  have hBridge19 : (q11EdgeS001G038082E0LogP1 * (q11EdgeS001G038082E0LogY ^ 2)) = q11EdgeS001G038082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E0LogY ^ 2) 1 q11EdgeS001G038082E0LogP1 q11EdgeS001G038082E0LogP2 q11EdgeS001G038082E0LogP1_exact hBridge19
theorem q11EdgeS001G038082E0LogP3_exact : (q11EdgeS001G038082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082E0LogP3 := by
  have hBridge1 : q11EdgeS001G038082E0LogP3 = N3.frac (13118798887026905144168793224119933200914863741746203720838178140625) (716435294160436057049758049530139173586358192657368362835582548973449681) := rfl
  have hBridge2 : q11EdgeS001G038082E0LogP2 = N3.frac (556240640186714739056279673438316462659750625) (800665867870556010344297818482266641532713847521) := rfl
  have hBridge3 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt4 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge8 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge10 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge9.trans hBridge8
  have hInt11 : (800665867870556010344297818482266641532713847521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (716435294160436057049758049530139173586358192657368362835582548973449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556240640186714739056279673438316462659750625 : Int) * (23584754401661992695025 : Int) * (716435294160436057049758049530139173586358192657368362835582548973449681 : Int) = (13118798887026905144168793224119933200914863741746203720838178140625 : Int) * 800665867870556010344297818482266641532713847521 * 894799345032480458142961 := rfl
  have hBridge15 : (q11EdgeS001G038082E0LogP2 * (q11EdgeS001G038082E0LogY ^ 2)) = N3.frac (13118798887026905144168793224119933200914863741746203720838178140625) (716435294160436057049758049530139173586358192657368362835582548973449681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (716435294160436057049758049530139173586358192657368362835582548973449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (716435294160436057049758049530139173586358192657368362835582548973449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13118798887026905144168793224119933200914863741746203720838178140625 : Int) * 716435294160436057049758049530139173586358192657368362835582548973449681 = (13118798887026905144168793224119933200914863741746203720838178140625 : Int) * 716435294160436057049758049530139173586358192657368362835582548973449681 := rfl
  have hBridge19 : (q11EdgeS001G038082E0LogP2 * (q11EdgeS001G038082E0LogY ^ 2)) = q11EdgeS001G038082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E0LogY ^ 2) 2 q11EdgeS001G038082E0LogP2 q11EdgeS001G038082E0LogP3 q11EdgeS001G038082E0LogP2_exact hBridge19
theorem q11EdgeS001G038082E0LogP4_exact : (q11EdgeS001G038082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082E0LogP4 := by
  have hBridge1 : q11EdgeS001G038082E0LogP4 = N3.frac (309403649795326251935058396925494909502039963272960711074060022311647813939848387187890625) (641065831972910655346624129829206459673730677405901663533644522594973135356061737262627237845441) := rfl
  have hBridge2 : q11EdgeS001G038082E0LogP3 = N3.frac (13118798887026905144168793224119933200914863741746203720838178140625) (716435294160436057049758049530139173586358192657368362835582548973449681) := rfl
  have hBridge3 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt4 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge8 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge10 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge9.trans hBridge8
  have hInt11 : (716435294160436057049758049530139173586358192657368362835582548973449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (641065831972910655346624129829206459673730677405901663533644522594973135356061737262627237845441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13118798887026905144168793224119933200914863741746203720838178140625 : Int) * (23584754401661992695025 : Int) * (641065831972910655346624129829206459673730677405901663533644522594973135356061737262627237845441 : Int) = (309403649795326251935058396925494909502039963272960711074060022311647813939848387187890625 : Int) * 716435294160436057049758049530139173586358192657368362835582548973449681 * 894799345032480458142961 := rfl
  have hBridge15 : (q11EdgeS001G038082E0LogP3 * (q11EdgeS001G038082E0LogY ^ 2)) = N3.frac (309403649795326251935058396925494909502039963272960711074060022311647813939848387187890625) (641065831972910655346624129829206459673730677405901663533644522594973135356061737262627237845441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (641065831972910655346624129829206459673730677405901663533644522594973135356061737262627237845441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (641065831972910655346624129829206459673730677405901663533644522594973135356061737262627237845441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309403649795326251935058396925494909502039963272960711074060022311647813939848387187890625 : Int) * 641065831972910655346624129829206459673730677405901663533644522594973135356061737262627237845441 = (309403649795326251935058396925494909502039963272960711074060022311647813939848387187890625 : Int) * 641065831972910655346624129829206459673730677405901663533644522594973135356061737262627237845441 := rfl
  have hBridge19 : (q11EdgeS001G038082E0LogP3 * (q11EdgeS001G038082E0LogY ^ 2)) = q11EdgeS001G038082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E0LogY ^ 2) 3 q11EdgeS001G038082E0LogP3 q11EdgeS001G038082E0LogP4 q11EdgeS001G038082E0LogP3_exact hBridge19
theorem q11EdgeS001G038082E0LogP5_exact : (q11EdgeS001G038082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082E0LogP5 := by
  have hBridge1 : q11EdgeS001G038082E0LogP5 = N3.frac (7297209091400606525534782608248192365442798291553012410826345828987651329918567765801045428949802020888681640625) (573625286572062624069958613415786682675535943660481595316525653587979442032709814810921778109463559025442309441600090801) := rfl
  have hBridge2 : q11EdgeS001G038082E0LogP4 = N3.frac (309403649795326251935058396925494909502039963272960711074060022311647813939848387187890625) (641065831972910655346624129829206459673730677405901663533644522594973135356061737262627237845441) := rfl
  have hBridge3 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt4 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge8 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge10 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge9.trans hBridge8
  have hInt11 : (641065831972910655346624129829206459673730677405901663533644522594973135356061737262627237845441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (573625286572062624069958613415786682675535943660481595316525653587979442032709814810921778109463559025442309441600090801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309403649795326251935058396925494909502039963272960711074060022311647813939848387187890625 : Int) * (23584754401661992695025 : Int) * (573625286572062624069958613415786682675535943660481595316525653587979442032709814810921778109463559025442309441600090801 : Int) = (7297209091400606525534782608248192365442798291553012410826345828987651329918567765801045428949802020888681640625 : Int) * 641065831972910655346624129829206459673730677405901663533644522594973135356061737262627237845441 * 894799345032480458142961 := rfl
  have hBridge15 : (q11EdgeS001G038082E0LogP4 * (q11EdgeS001G038082E0LogY ^ 2)) = N3.frac (7297209091400606525534782608248192365442798291553012410826345828987651329918567765801045428949802020888681640625) (573625286572062624069958613415786682675535943660481595316525653587979442032709814810921778109463559025442309441600090801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (573625286572062624069958613415786682675535943660481595316525653587979442032709814810921778109463559025442309441600090801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (573625286572062624069958613415786682675535943660481595316525653587979442032709814810921778109463559025442309441600090801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7297209091400606525534782608248192365442798291553012410826345828987651329918567765801045428949802020888681640625 : Int) * 573625286572062624069958613415786682675535943660481595316525653587979442032709814810921778109463559025442309441600090801 = (7297209091400606525534782608248192365442798291553012410826345828987651329918567765801045428949802020888681640625 : Int) * 573625286572062624069958613415786682675535943660481595316525653587979442032709814810921778109463559025442309441600090801 := rfl
  have hBridge19 : (q11EdgeS001G038082E0LogP4 * (q11EdgeS001G038082E0LogY ^ 2)) = q11EdgeS001G038082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E0LogY ^ 2) 4 q11EdgeS001G038082E0LogP4 q11EdgeS001G038082E0LogP5 q11EdgeS001G038082E0LogP4_exact hBridge19
theorem q11EdgeS001G038082E0LogP6_exact : (q11EdgeS001G038082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082E0LogP6 := by
  have hBridge1 : q11EdgeS001G038082E0LogP6 = N3.frac (172102884238258365119753002064218186009383356978544298299546924215464708240554647157430761559895503111705964850066658845421582275390625) (513279530718750543427028090089656860922247459127492186661314155264318422149666950402282100677175481507688555675394496725752478547138657439001761) := rfl
  have hBridge2 : q11EdgeS001G038082E0LogP5 = N3.frac (7297209091400606525534782608248192365442798291553012410826345828987651329918567765801045428949802020888681640625) (573625286572062624069958613415786682675535943660481595316525653587979442032709814810921778109463559025442309441600090801) := rfl
  have hBridge3 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hInt4 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge8 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge10 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge9.trans hBridge8
  have hInt11 : (573625286572062624069958613415786682675535943660481595316525653587979442032709814810921778109463559025442309441600090801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (513279530718750543427028090089656860922247459127492186661314155264318422149666950402282100677175481507688555675394496725752478547138657439001761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7297209091400606525534782608248192365442798291553012410826345828987651329918567765801045428949802020888681640625 : Int) * (23584754401661992695025 : Int) * (513279530718750543427028090089656860922247459127492186661314155264318422149666950402282100677175481507688555675394496725752478547138657439001761 : Int) = (172102884238258365119753002064218186009383356978544298299546924215464708240554647157430761559895503111705964850066658845421582275390625 : Int) * 573625286572062624069958613415786682675535943660481595316525653587979442032709814810921778109463559025442309441600090801 * 894799345032480458142961 := rfl
  have hBridge15 : (q11EdgeS001G038082E0LogP5 * (q11EdgeS001G038082E0LogY ^ 2)) = N3.frac (172102884238258365119753002064218186009383356978544298299546924215464708240554647157430761559895503111705964850066658845421582275390625) (513279530718750543427028090089656860922247459127492186661314155264318422149666950402282100677175481507688555675394496725752478547138657439001761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (513279530718750543427028090089656860922247459127492186661314155264318422149666950402282100677175481507688555675394496725752478547138657439001761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (513279530718750543427028090089656860922247459127492186661314155264318422149666950402282100677175481507688555675394496725752478547138657439001761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172102884238258365119753002064218186009383356978544298299546924215464708240554647157430761559895503111705964850066658845421582275390625 : Int) * 513279530718750543427028090089656860922247459127492186661314155264318422149666950402282100677175481507688555675394496725752478547138657439001761 = (172102884238258365119753002064218186009383356978544298299546924215464708240554647157430761559895503111705964850066658845421582275390625 : Int) * 513279530718750543427028090089656860922247459127492186661314155264318422149666950402282100677175481507688555675394496725752478547138657439001761 := rfl
  have hBridge19 : (q11EdgeS001G038082E0LogP5 * (q11EdgeS001G038082E0LogY ^ 2)) = q11EdgeS001G038082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E0LogY ^ 2) 5 q11EdgeS001G038082E0LogP5 q11EdgeS001G038082E0LogP6 q11EdgeS001G038082E0LogP5_exact hBridge19
def q11EdgeS001G038082E0LogPositive : QI := ⟨((1926171054607 : Rat) / 1099511627776), ((240771381857 : Rat) / 137438953472)⟩
theorem q11EdgeS001G038082E0LogPositive_exact : logPos q11EdgeS001G038082E0LogArgument q11EdgeS001G038082E0LogK = q11EdgeS001G038082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082E0LogArgument q11EdgeS001G038082E0LogK q11EdgeS001G038082E0LogDown q11EdgeS001G038082E0LogUp q11EdgeS001G038082E0LogY q11EdgeS001G038082E0LogH0 q11EdgeS001G038082E0LogP6 q11EdgeS001G038082E0LogPositive
    q11EdgeS001G038082E0LogDown_exact q11EdgeS001G038082E0LogUp_exact q11EdgeS001G038082E0LogY_exact q11EdgeS001G038082E0LogH0_exact q11EdgeS001G038082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E0LogDown = N3.frac (396182527143) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G038082E0LogUp = N3.frac (792365054287) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082E0LogY = N3.frac (-153573286745) (945938341031) := rfl
  have hBridge7 : q11EdgeS001G038082E0LogH0 = N3.frac (401071195617497492947111672934939705645281023358346984017269197912006125495572328787917783668152853632633843587992413767868) (397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093) := rfl
  have hBridge8 : q11EdgeS001G038082E0LogP6 = N3.frac (172102884238258365119753002064218186009383356978544298299546924215464708240554647157430761559895503111705964850066658845421582275390625) (513279530718750543427028090089656860922247459127492186661314155264318422149666950402282100677175481507688555675394496725752478547138657439001761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (396182527143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396182527142 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (945938341031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945938341030 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-153573286745 : Int) * 1 < (0 : Int) * 945938341031 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153573286744 rfl
  have hBridge16 : q11EdgeS001G038082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G038082E0LogY) = N3.frac (153573286745) (945938341031) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-153573286745) (945938341031))
  have hInt18 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-153573286745 : Int) * (401071195617497492947111672934939705645281023358346984017269197912006125495572328787917783668152853632633843587992413767868 : Int) * (376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883 : Int) = (-61593821729725929823685396067174151144348637856318464265690014562796671988927984476834316082754116115414492150930238598457478231309660 : Int) * 945938341031 * 397522323594439398480481319097140171094146408956713745554352277936469753328667901663968792229858246404631520443028862925093 := rfl
  have hBridge22 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogH0) = N3.frac (-61593821729725929823685396067174151144348637856318464265690014562796671988927984476834316082754116115414492150930238598457478231309660) (376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61593821729725929823685396067174151144348637856318464265690014562796671988927984476834316082754116115414492150930238598457478231309660 : Int) * (376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883 : Int) = (-123187643459451859647370792134348302288697275712636928531380029125593343977855968953668632165508232230828984301860477196914956462619320 : Int) * 1 * 376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogH0)) = N3.frac (-123187643459451859647370792134348302288697275712636928531380029125593343977855968953668632165508232230828984301860477196914956462619320) (376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (513279530718750543427028090089656860922247459127492186661314155264318422149666950402282100677175481507688555675394496725752478547138657439001761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (485530787773265092094492672946046423072837854167114937773818098697046523557187479852703688391033096664251531027007149979225460932016758749777932877027555591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153573286745 : Int) * (172102884238258365119753002064218186009383356978544298299546924215464708240554647157430761559895503111705964850066658845421582275390625 : Int) * (485530787773265092094492672946046423072837854167114937773818098697046523557187479852703688391033096664251531027007149979225460932016758749777932877027555591 : Int) = (26430405590763592805930734049582756384262777541896680335441135696124345802054463265750413502521555591610059906046177931232019285190174010009765625 : Int) * 945938341031 * 513279530718750543427028090089656860922247459127492186661314155264318422149666950402282100677175481507688555675394496725752478547138657439001761 := rfl
  have hBridge32 : ((-q11EdgeS001G038082E0LogY) * q11EdgeS001G038082E0LogP6) = N3.frac (26430405590763592805930734049582756384262777541896680335441135696124345802054463265750413502521555591610059906046177931232019285190174010009765625) (485530787773265092094492672946046423072837854167114937773818098697046523557187479852703688391033096664251531027007149979225460932016758749777932877027555591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (945938341031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-153573286745 : Int) * (-153573286745 : Int) * (894799345032480458142961 : Int) = (23584754401661992695025 : Int) * 945938341031 * 945938341031 := rfl
  have hBridge37 : (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) = N3.frac (23584754401661992695025) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G038082E0LogY ^ 2) = (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogY) := pow_two q11EdgeS001G038082E0LogY
  have hBridge39 : (q11EdgeS001G038082E0LogY ^ 2) = N3.frac (23584754401661992695025) (894799345032480458142961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 894799345032480458142961 - (23584754401661992695025 : Int) * 1) * (894799345032480458142961 : Int) = (871214590630818465447936 : Int) * 1 * 894799345032480458142961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G038082E0LogY ^ 2)) = N3.frac (871214590630818465447936) (894799345032480458142961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (485530787773265092094492672946046423072837854167114937773818098697046523557187479852703688391033096664251531027007149979225460932016758749777932877027555591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (894799345032480458142961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (472733366264577842673249358963937669510267881375127304390270012899939273963314620654079635010332701099384960838158174033720935953566624562591764229774114816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (871214590630818465447936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (26430405590763592805930734049582756384262777541896680335441135696124345802054463265750413502521555591610059906046177931232019285190174010009765625 : Int) * 894799345032480458142961 * (472733366264577842673249358963937669510267881375127304390270012899939273963314620654079635010332701099384960838158174033720935953566624562591764229774114816 : Int) = (26430405590763592805930734049582756384262777541896680335441135696124345802054463265750413502521555591610059906046177931232019285190174010009765625 : Int) * 485530787773265092094492672946046423072837854167114937773818098697046523557187479852703688391033096664251531027007149979225460932016758749777932877027555591 * (871214590630818465447936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G038082E0LogY) * q11EdgeS001G038082E0LogP6) / ((1 : Rat) - (q11EdgeS001G038082E0LogY ^ 2))) = N3.frac (26430405590763592805930734049582756384262777541896680335441135696124345802054463265750413502521555591610059906046177931232019285190174010009765625) (472733366264577842673249358963937669510267881375127304390270012899939273963314620654079635010332701099384960838158174033720935953566624562591764229774114816) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (472733366264577842673249358963937669510267881375127304390270012899939273963314620654079635010332701099384960838158174033720935953566624562591764229774114816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (236366683132288921336624679481968834755133940687563652195135006449969636981657310327039817505166350549692480419079087016860467976783312281295882114887057408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (26430405590763592805930734049582756384262777541896680335441135696124345802054463265750413502521555591610059906046177931232019285190174010009765625 : Int) * (236366683132288921336624679481968834755133940687563652195135006449969636981657310327039817505166350549692480419079087016860467976783312281295882114887057408 : Int) = (26430405590763592805930734049582756384262777541896680335441135696124345802054463265750413502521555591610059906046177931232019285190174010009765625 : Int) * 1 * 472733366264577842673249358963937669510267881375127304390270012899939273963314620654079635010332701099384960838158174033720935953566624562591764229774114816 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G038082E0LogY) * q11EdgeS001G038082E0LogP6) / ((1 : Rat) - (q11EdgeS001G038082E0LogY ^ 2)))) = N3.frac (26430405590763592805930734049582756384262777541896680335441135696124345802054463265750413502521555591610059906046177931232019285190174010009765625) (236366683132288921336624679481968834755133940687563652195135006449969636981657310327039817505166350549692480419079087016860467976783312281295882114887057408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G038082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G038082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G038082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G038082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((792365054287 : Int) * 549755813888 - (396182527143 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G038082E0LogUp - q11EdgeS001G038082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792365054286 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (396182527143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (792365054286 : Int) = (1 : Int) * 1099511627776 * (396182527143 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G038082E0LogUp - q11EdgeS001G038082E0LogDown) / q11EdgeS001G038082E0LogDown) = N3.frac (1) (792365054286) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (236366683132288921336624679481968834755133940687563652195135006449969636981657310327039817505166350549692480419079087016860467976783312281295882114887057408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-123187643459451859647370792134348302288697275712636928531380029125593343977855968953668632165508232230828984301860477196914956462619320 : Int) * 236366683132288921336624679481968834755133940687563652195135006449969636981657310327039817505166350549692480419079087016860467976783312281295882114887057408 - (26430405590763592805930734049582756384262777541896680335441135696124345802054463265750413502521555591610059906046177931232019285190174010009765625 : Int) * 376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883) * (54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248 : Int) = (-17887145400655685980909820163520731845232252002215598771851944067643144546419905090233418151461655628271229397839585995908658408983315035686838072942863813295 : Int) * 376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883 * 236366683132288921336624679481968834755133940687563652195135006449969636981657310327039817505166350549692480419079087016860467976783312281295882114887057408 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082E0LogY) * q11EdgeS001G038082E0LogP6) / ((1 : Rat) - (q11EdgeS001G038082E0LogY ^ 2))))) = N3.frac (-17887145400655685980909820163520731845232252002215598771851944067643144546419905090233418151461655628271229397839585995908658408983315035686838072942863813295) (54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G038082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (26035644437579508222942495803992653288095445775426484898126691098186009475118083327077006265494073379983407486346849966475853015249702995767282852429824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17887145400655685980909820163520731845232252002215598771851944067643144546419905090233418151461655628271229397839585995908658408983315035686838072942863813295 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248) * (26035644437579508222942495803992653288095445775426484898126691098186009475118083327077006265494073379983407486346849966475853015249702995767282852429824000000000000000000000 : Int) = (45610345026693622343786897713464087727702137167692467385808280490048547118876492330553620511462761594924875466535686028621089280477926812749637915386894214197338822191010949 : Int) * 54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082E0LogY) * q11EdgeS001G038082E0LogP6) / ((1 : Rat) - (q11EdgeS001G038082E0LogY ^ 2))))) + ((q11EdgeS001G038082E0LogK : Rat) * L2.lo)) = N3.frac (45610345026693622343786897713464087727702137167692467385808280490048547118876492330553620511462761594924875466535686028621089280477926812749637915386894214197338822191010949) (26035644437579508222942495803992653288095445775426484898126691098186009475118083327077006265494073379983407486346849966475853015249702995767282852429824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (236366683132288921336624679481968834755133940687563652195135006449969636981657310327039817505166350549692480419079087016860467976783312281295882114887057408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-123187643459451859647370792134348302288697275712636928531380029125593343977855968953668632165508232230828984301860477196914956462619320 : Int) * 236366683132288921336624679481968834755133940687563652195135006449969636981657310327039817505166350549692480419079087016860467976783312281295882114887057408 + (26430405590763592805930734049582756384262777541896680335441135696124345802054463265750413502521555591610059906046177931232019285190174010009765625 : Int) * 376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883) * (54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248 : Int) = (-17887145388444838597977040287180732714325018552686195547495677752669339854810457329684256122684964590106270714515738319315324204754122125928977680318352094545 : Int) * 376031607303712353455092041221135312181264354203539879959238245232980022476429904993154483749268832828291960802729884744212774441390883 * 236366683132288921336624679481968834755133940687563652195135006449969636981657310327039817505166350549692480419079087016860467976783312281295882114887057408 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082E0LogY) * q11EdgeS001G038082E0LogP6) / ((1 : Rat) - (q11EdgeS001G038082E0LogY ^ 2))))) = N3.frac (-17887145388444838597977040287180732714325018552686195547495677752669339854810457329684256122684964590106270714515738319315324204754122125928977680318352094545) (54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792365054286 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17887145388444838597977040287180732714325018552686195547495677752669339854810457329684256122684964590106270714515738319315324204754122125928977680318352094545 : Int) * 792365054286 + (1 : Int) * 54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248) * (54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248 : Int) = (-17887145388375930077203418557154884696331859723040999565618994492430120907552939373538864704112933204012238795543595166027326817554197083092019877172216100177 : Int) * 54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248 * 792365054286 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082E0LogY) * q11EdgeS001G038082E0LogP6) / ((1 : Rat) - (q11EdgeS001G038082E0LogY ^ 2))))) + ((q11EdgeS001G038082E0LogUp - q11EdgeS001G038082E0LogDown) / q11EdgeS001G038082E0LogDown)) = N3.frac (-17887145388375930077203418557154884696331859723040999565618994492430120907552939373538864704112933204012238795543595166027326817554197083092019877172216100177) (54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G038082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (26035644437579508222942495803992653288095445775426484898126691098186009475118083327077006265494073379983407486346849966475853015249702995767282852429824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17887145388375930077203418557154884696331859723040999565618994492430120907552939373538864704112933204012238795543595166027326817554197083092019877172216100177 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248) * (26035644437579508222942495803992653288095445775426484898126691098186009475118083327077006265494073379983407486346849966475853015249702995767282852429824000000000000000000000 : Int) = (45610345032549066252416412273103314341408093236711595998669082852542779892580160102925094971004564449613343062507304256967088273569290605120196892551429044542939926119394171 : Int) * 54600703803558740828760300960334800828435940298827203657076186489942986142762838685546197843693426976978962976807269100894768102636945136979348768538910261248 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082E0LogY) * q11EdgeS001G038082E0LogP6) / ((1 : Rat) - (q11EdgeS001G038082E0LogY ^ 2))))) + ((q11EdgeS001G038082E0LogUp - q11EdgeS001G038082E0LogDown) / q11EdgeS001G038082E0LogDown)) + ((q11EdgeS001G038082E0LogK : Rat) * L2.hi)) = N3.frac (45610345032549066252416412273103314341408093236711595998669082852542779892580160102925094971004564449613343062507304256967088273569290605120196892551429044542939926119394171) (26035644437579508222942495803992653288095445775426484898126691098186009475118083327077006265494073379983407486346849966475853015249702995767282852429824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (26035644437579508222942495803992653288095445775426484898126691098186009475118083327077006265494073379983407486346849966475853015249702995767282852429824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1926171054607 : Int) * 26035644437579508222942495803992653288095445775426484898126691098186009475118083327077006265494073379983407486346849966475853015249702995767282852429824000000000000000000000 ≤ (45610345026693622343786897713464087727702137167692467385808280490048547118876492330553620511462761594924875466535686028621089280477926812749637915386894214197338822191010949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19496138257360569498910183993730897596559791720206331784596156598633970695770670701536711813182722506608607202838401917068656323555465690030167729833249674637079330028519424 rfl
  have hInt115 : (45610345026693622343786897713464087727702137167692467385808280490048547118876492330553620511462761594924875466535686028621089280477926812749637915386894214197338822191010949 : Int) * 1099511627776 < ((1926171054607 : Int)+1) * 26035644437579508222942495803992653288095445775426484898126691098186009475118083327077006265494073379983407486346849966475853015249702995767282852429824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6539506180218938724032311810261755691535654055220153113530534499552038779347412625540294452311350873374800283508448049407196691694237305737115122596574325362920669971480575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082E0LogY) * q11EdgeS001G038082E0LogP6) / ((1 : Rat) - (q11EdgeS001G038082E0LogY ^ 2))))) + ((q11EdgeS001G038082E0LogK : Rat) * L2.lo))) = N3.frac (1926171054607) 1099511627776 := root129_rdn_cert (1926171054607 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (26035644437579508222942495803992653288095445775426484898126691098186009475118083327077006265494073379983407486346849966475853015249702995767282852429824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1926171054856 : Int)-1) * 26035644437579508222942495803992653288095445775426484898126691098186009475118083327077006265494073379983407486346849966475853015249702995767282852429824000000000000000000000 < (45610345032549066252416412273103314341408093236711595998669082852542779892580160102925094971004564449613343062507304256967088273569290605120196892551429044542939926119394171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784981065943896994789109941128991422457544222115810740637052675670821528157728346456669846853124092507009134362227261799490178770913500931324618376768096116263879176093695 rfl
  have hInt119 : (45610345032549066252416412273103314341408093236711595998669082852542779892580160102925094971004564449613343062507304256967088273569290605120196892551429044542939926119394171 : Int) * 1099511627776 ≤ (1926171054856 : Int) * 26035644437579508222942495803992653288095445775426484898126691098186009475118083327077006265494073379983407486346849966475853015249702995767282852429824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25250663371635611228153385862863661865637901553310674157489638422515187946960354980620336418640949287476398351984622704676362836478789494835958234053055903883736120823906304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082E0LogY) * q11EdgeS001G038082E0LogP6) / ((1 : Rat) - (q11EdgeS001G038082E0LogY ^ 2))))) + ((q11EdgeS001G038082E0LogUp - q11EdgeS001G038082E0LogDown) / q11EdgeS001G038082E0LogDown)) + ((q11EdgeS001G038082E0LogK : Rat) * L2.hi))) = N3.frac (1926171054856) 1099511627776 := root129_rup_cert (1926171054856 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G038082E0LogPositive.lo = N3.frac (1926171054607) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G038082E0LogPositive.hi = N3.frac (240771381857) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1926171054607 : Int) * 1099511627776 = (1926171054607 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082E0LogY) * q11EdgeS001G038082E0LogP6) / ((1 : Rat) - (q11EdgeS001G038082E0LogY ^ 2))))) + ((q11EdgeS001G038082E0LogK : Rat) * L2.lo))) = q11EdgeS001G038082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1926171054856 : Int) * 137438953472 = (240771381857 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G038082E0LogY * q11EdgeS001G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082E0LogY) * q11EdgeS001G038082E0LogP6) / ((1 : Rat) - (q11EdgeS001G038082E0LogY ^ 2))))) + ((q11EdgeS001G038082E0LogUp - q11EdgeS001G038082E0LogDown) / q11EdgeS001G038082E0LogDown)) + ((q11EdgeS001G038082E0LogK : Rat) * L2.hi))) = q11EdgeS001G038082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G038082E0LogValue : QI := ⟨((1926171054607 : Rat) / 1099511627776), ((240771381857 : Rat) / 137438953472)⟩
theorem q11EdgeS001G038082E0LogValue_exact : logI q11EdgeS001G038082E0LogArgument = q11EdgeS001G038082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082E0LogArgument q11EdgeS001G038082E0LogK q11EdgeS001G038082E0LogPositive q11EdgeS001G038082E0LogValue q11EdgeS001G038082E0LogK_exact q11EdgeS001G038082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E0LogArgument = N3.frac (9073735599165986884383153340176495425050481) (1573876482921484851173882678244162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt7 : (0 : Int) * 1573876482921484851173882678244162025000000 < (9073735599165986884383153340176495425050481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9073735599165986884383153340176495425050480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082E0LogPositive.lo = N3.frac (1926171054607) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G038082E0LogPositive.hi = N3.frac (240771381857) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G038082E0LogValue.lo = N3.frac (1926171054607) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G038082E0LogValue.hi = N3.frac (240771381857) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1926171054607 : Int) * 1099511627776 = (1926171054607 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G038082E0LogPositive.lo = q11EdgeS001G038082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (240771381857 : Int) * 137438953472 = (240771381857 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G038082E0LogPositive.hi = q11EdgeS001G038082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082E0AtanMagnitude : Rat := ((3007317740527880908441 : Rat) / 172556097175000000000)
def q11EdgeS001G038082E0AtanReduced : Rat := ((172556097175000000000 : Rat) / 3007317740527880908441)
def q11EdgeS001G038082E0AtanRatio : Rat := ((172556097175000000000 : Rat) / 3007317740527880908441)
def q11EdgeS001G038082E0AtanDown : Rat := ((63088589785 : Rat) / 1099511627776)
def q11EdgeS001G038082E0AtanUp : Rat := ((31544294893 : Rat) / 549755813888)
def q11EdgeS001G038082E0AtanIndex : Nat := 0
theorem q11EdgeS001G038082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082E0AtanArgument = q11EdgeS001G038082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082E0AtanArgument = N3.frac (3007317740527880908441) (172556097175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (0 : Int) * 172556097175000000000 ≤ (3007317740527880908441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007317740527880908441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082E0AtanMagnitude = N3.frac (3007317740527880908441) (172556097175000000000) := rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007317740527880908441 : Int) * 172556097175000000000 = (3007317740527880908441 : Int) * 172556097175000000000 := rfl
  have hBridge11 : q11EdgeS001G038082E0AtanArgument = q11EdgeS001G038082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082E0AtanMagnitude = q11EdgeS001G038082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G038082E0AtanMagnitude = N3.frac (3007317740527880908441) (172556097175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (1 : Int) * 172556097175000000000 < (3007317740527880908441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2834761643352880908440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007317740527880908441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007317740527880908441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 172556097175000000000 * (3007317740527880908441 : Int) = (172556097175000000000 : Int) * 1 * (3007317740527880908441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082E0AtanMagnitude) = N3.frac (172556097175000000000) (3007317740527880908441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082E0AtanReduced = N3.frac (172556097175000000000) (3007317740527880908441) := rfl
  have hInt14 : (3007317740527880908441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007317740527880908441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (172556097175000000000 : Int) * 3007317740527880908441 = (172556097175000000000 : Int) * 3007317740527880908441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082E0AtanMagnitude) = q11EdgeS001G038082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082E0AtanIndex_exact : atIdx q11EdgeS001G038082E0AtanReduced = q11EdgeS001G038082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G038082E0AtanReduced = N3.frac (172556097175000000000) (3007317740527880908441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007317740527880908441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007317740527880908440 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (172556097175000000000 : Int) * 8 < (1 : Int) * 3007317740527880908441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1626868963127880908440 rfl
  have hBridge13 : q11EdgeS001G038082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082E0AtanIndex]
theorem q11EdgeS001G038082E0AtanRatio_exact : (q11EdgeS001G038082E0AtanReduced - (q11EdgeS001G038082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082E0AtanReduced * ((q11EdgeS001G038082E0AtanIndex : Rat) / 4)) = q11EdgeS001G038082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G038082E0AtanReduced = N3.frac (172556097175000000000) (3007317740527880908441) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007317740527880908441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007317740527880908441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((172556097175000000000 : Int) * 1 - (0 : Int) * 3007317740527880908441) * (3007317740527880908441 : Int) = (172556097175000000000 : Int) * 3007317740527880908441 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082E0AtanReduced - ((q11EdgeS001G038082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (172556097175000000000) (3007317740527880908441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007317740527880908441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172556097175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007317740527880908441 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082E0AtanReduced * ((q11EdgeS001G038082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082E0AtanReduced * ((q11EdgeS001G038082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007317740527880908441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007317740527880908441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (172556097175000000000 : Int) * 1 * (3007317740527880908441 : Int) = (172556097175000000000 : Int) * 3007317740527880908441 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082E0AtanReduced - ((q11EdgeS001G038082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082E0AtanReduced * ((q11EdgeS001G038082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (172556097175000000000) (3007317740527880908441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082E0AtanRatio = N3.frac (172556097175000000000) (3007317740527880908441) := rfl
  have hInt35 : (3007317740527880908441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007317740527880908441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (172556097175000000000 : Int) * 3007317740527880908441 = (172556097175000000000 : Int) * 3007317740527880908441 := rfl
  have hBridge38 : ((q11EdgeS001G038082E0AtanReduced - ((q11EdgeS001G038082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082E0AtanReduced * ((q11EdgeS001G038082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082E0AtanDown_exact : rdn q11EdgeS001G038082E0AtanRatio = q11EdgeS001G038082E0AtanDown := by
  have hBridge1 : q11EdgeS001G038082E0AtanRatio = N3.frac (172556097175000000000) (3007317740527880908441) := rfl
  have hInt2 : 0 < (3007317740527880908441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63088589785 : Int) * 3007317740527880908441 ≤ (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2241337144832607124815 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 < ((63088589785 : Int)+1) * 3007317740527880908441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765980595695273783625 rfl
  have hBridge5 : (rdn q11EdgeS001G038082E0AtanRatio) = N3.frac (63088589785) 1099511627776 := root129_rdn_cert (63088589785 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63088589785 : Int) * 1099511627776 = (63088589785 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082E0AtanRatio) = q11EdgeS001G038082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082E0AtanUp_exact : rup q11EdgeS001G038082E0AtanRatio = q11EdgeS001G038082E0AtanUp := by
  have hBridge1 : q11EdgeS001G038082E0AtanRatio = N3.frac (172556097175000000000) (3007317740527880908441) := rfl
  have hInt2 : 0 < (3007317740527880908441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63088589786 : Int)-1) * 3007317740527880908441 < (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2241337144832607124814 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 ≤ (63088589786 : Int) * 3007317740527880908441 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 765980595695273783626 rfl
  have hBridge5 : (rup q11EdgeS001G038082E0AtanRatio) = N3.frac (63088589786) 1099511627776 := root129_rup_cert (63088589786 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082E0AtanUp = N3.frac (31544294893) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63088589786 : Int) * 549755813888 = (31544294893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082E0AtanRatio) = q11EdgeS001G038082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082E0AtanH0 : Rat := ((1787539168101828179021215272291646222755712478901554751229288977536307146946044915649654665110241484612920230598200556532593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G038082E0AtanH1 : Rat := ((492440607583843460893376722897962538474008851217653230396165349722220863546203655883267332256838271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G038082E0AtanH2 : Rat := ((1221552941882009091973522032378363675811674797071088914240054784992851335893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G038082E0AtanH3 : Rat := ((144319156879782864199508475749259120251888304552799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G038082E0AtanH4 : Rat := ((13262362484311380864651911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G038082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082E0AtanP1 : Rat := ((3980170161060006346225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G038082E0AtanP2 : Rat := ((15841754510992436858434360746037274571750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G038082E0AtanP3 : Rat := ((63052878603489849486615091552970922806609153152808481608110140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G038082E0AtanP4 : Rat := ((250961185986549222256970462692984981542537771089578529406658753395631692491277187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G038082E0AtanP5 : Rat := ((998868224047893825600296400692738773060698291387355676867785249699652999176394385764470468369634221181640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G038082E0AtanP6 : Rat := ((3975665500186428072035806434673949748186531793863398322376372393343840624618467964918606893529841471860416359003224380957275390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G038082E0AtanH6_exact : hsum (-q11EdgeS001G038082E0AtanDown ^ 2) 6 0 = q11EdgeS001G038082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge8 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (-3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082E0AtanH5_exact : hsum (-q11EdgeS001G038082E0AtanDown ^ 2) 5 1 = q11EdgeS001G038082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge8 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (-3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3980170161060006346225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH6)) = q11EdgeS001G038082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082E0AtanDown ^ 2) 5 0 q11EdgeS001G038082E0AtanH6 q11EdgeS001G038082E0AtanH5 q11EdgeS001G038082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ec8bc7b3115fc44d : q11EdgeS001G038082E0AtanH4 = N3.frac (13262362484311380864651911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanH4_exact : hsum (-q11EdgeS001G038082E0AtanDown ^ 2) 4 2 = q11EdgeS001G038082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge8 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (-3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E0AtanH4 = N3.frac (13262362484311380864651911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec8bc7b3115fc44d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3980170161060006346225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3980170161060006346225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH5) = N3.frac (-3980170161060006346225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3980170161060006346225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13262362484311380864651911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH5)) = N3.frac (13262362484311380864651911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13262362484311380864651911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13262362484311380864651911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH5)) = q11EdgeS001G038082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082E0AtanDown ^ 2) 4 1 q11EdgeS001G038082E0AtanH5 q11EdgeS001G038082E0AtanH4 q11EdgeS001G038082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d187bc577b56e328 : q11EdgeS001G038082E0AtanH3 = N3.frac (144319156879782864199508475749259120251888304552799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanH3_exact : hsum (-q11EdgeS001G038082E0AtanDown ^ 2) 3 3 = q11EdgeS001G038082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge8 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (-3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E0AtanH3 = N3.frac (144319156879782864199508475749259120251888304552799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d187bc577b56e328
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082E0AtanH4 = N3.frac (13262362484311380864651911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec8bc7b3115fc44d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3980170161060006346225 : Int) * (13262362484311380864651911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-52786459425217814665188955664699813435573885975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH4) = N3.frac (-52786459425217814665188955664699813435573885975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-52786459425217814665188955664699813435573885975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144319156879782864199508475749259120251888304552799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH4)) = N3.frac (144319156879782864199508475749259120251888304552799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144319156879782864199508475749259120251888304552799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144319156879782864199508475749259120251888304552799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH4)) = q11EdgeS001G038082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082E0AtanDown ^ 2) 3 2 q11EdgeS001G038082E0AtanH4 q11EdgeS001G038082E0AtanH3 q11EdgeS001G038082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1726aaf72db7e74c : q11EdgeS001G038082E0AtanH2 = N3.frac (1221552941882009091973522032378363675811674797071088914240054784992851335893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanH2_exact : hsum (-q11EdgeS001G038082E0AtanDown ^ 2) 2 4 = q11EdgeS001G038082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge8 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (-3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E0AtanH2 = N3.frac (1221552941882009091973522032378363675811674797071088914240054784992851335893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1726aaf72db7e74c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082E0AtanH3 = N3.frac (144319156879782864199508475749259120251888304552799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d187bc577b56e328
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3980170161060006346225 : Int) * (144319156879782864199508475749259120251888304552799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-574414801882249685540627127295771131354308692743004747643662500586833775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH3) = N3.frac (-574414801882249685540627127295771131354308692743004747643662500586833775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-574414801882249685540627127295771131354308692743004747643662500586833775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221552941882009091973522032378363675811674797071088914240054784992851335893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH3)) = N3.frac (1221552941882009091973522032378363675811674797071088914240054784992851335893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221552941882009091973522032378363675811674797071088914240054784992851335893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221552941882009091973522032378363675811674797071088914240054784992851335893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH3)) = q11EdgeS001G038082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082E0AtanDown ^ 2) 2 3 q11EdgeS001G038082E0AtanH3 q11EdgeS001G038082E0AtanH2 q11EdgeS001G038082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2dd0baef2da2744f : q11EdgeS001G038082E0AtanH1 = N3.frac (492440607583843460893376722897962538474008851217653230396165349722220863546203655883267332256838271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanH1_exact : hsum (-q11EdgeS001G038082E0AtanDown ^ 2) 1 5 = q11EdgeS001G038082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge8 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (-3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E0AtanH1 = N3.frac (492440607583843460893376722897962538474008851217653230396165349722220863546203655883267332256838271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2dd0baef2da2744f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082E0AtanH2 = N3.frac (1221552941882009091973522032378363675811674797071088914240054784992851335893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1726aaf72db7e74c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3980170161060006346225 : Int) * (1221552941882009091973522032378363675811674797071088914240054784992851335893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-972397713886768139873291227203999999215893446733559461601261684711893109124311172036909825510785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH2) = N3.frac (-972397713886768139873291227203999999215893446733559461601261684711893109124311172036909825510785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-972397713886768139873291227203999999215893446733559461601261684711893109124311172036909825510785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492440607583843460893376722897962538474008851217653230396165349722220863546203655883267332256838271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH2)) = N3.frac (492440607583843460893376722897962538474008851217653230396165349722220863546203655883267332256838271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492440607583843460893376722897962538474008851217653230396165349722220863546203655883267332256838271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492440607583843460893376722897962538474008851217653230396165349722220863546203655883267332256838271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH2)) = q11EdgeS001G038082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082E0AtanDown ^ 2) 1 4 q11EdgeS001G038082E0AtanH2 q11EdgeS001G038082E0AtanH1 q11EdgeS001G038082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_75126b34cc4f357f : q11EdgeS001G038082E0AtanH0 = N3.frac (1787539168101828179021215272291646222755712478901554751229288977536307146946044915649654665110241484612920230598200556532593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanH0_exact : hsum (-q11EdgeS001G038082E0AtanDown ^ 2) 0 6 = q11EdgeS001G038082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge8 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (-3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E0AtanH0 = N3.frac (1787539168101828179021215272291646222755712478901554751229288977536307146946044915649654665110241484612920230598200556532593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75126b34cc4f357f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082E0AtanH1 = N3.frac (492440607583843460893376722897962538474008851217653230396165349722220863546203655883267332256838271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2dd0baef2da2744f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3980170161060006346225 : Int) * (492440607583843460893376722897962538474008851217653230396165349722220863546203655883267332256838271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1959997412399473610336713906441006154773635529097143162357956546361655111626032228689564712894032572160667578913456376975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH1) = N3.frac (-1959997412399473610336713906441006154773635529097143162357956546361655111626032228689564712894032572160667578913456376975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1959997412399473610336713906441006154773635529097143162357956546361655111626032228689564712894032572160667578913456376975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787539168101828179021215272291646222755712478901554751229288977536307146946044915649654665110241484612920230598200556532593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH1)) = N3.frac (1787539168101828179021215272291646222755712478901554751229288977536307146946044915649654665110241484612920230598200556532593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787539168101828179021215272291646222755712478901554751229288977536307146946044915649654665110241484612920230598200556532593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787539168101828179021215272291646222755712478901554751229288977536307146946044915649654665110241484612920230598200556532593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082E0AtanDown ^ 2)) * q11EdgeS001G038082E0AtanH1)) = q11EdgeS001G038082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082E0AtanDown ^ 2) 0 5 q11EdgeS001G038082E0AtanH1 q11EdgeS001G038082E0AtanH0 q11EdgeS001G038082E0AtanH1_exact hBridge33
theorem q11EdgeS001G038082E0AtanP0_exact : (q11EdgeS001G038082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G038082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e7b18a917346dba5 : q11EdgeS001G038082E0AtanP1 = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanP1_exact : (q11EdgeS001G038082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G038082E0AtanP1 = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e7b18a917346dba5
  have hBridge2 : q11EdgeS001G038082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge10 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3980170161060006346225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E0AtanP0 * (q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3980170161060006346225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3980170161060006346225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082E0AtanP0 * (q11EdgeS001G038082E0AtanDown ^ 2)) = q11EdgeS001G038082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E0AtanDown ^ 2) 0 q11EdgeS001G038082E0AtanP0 q11EdgeS001G038082E0AtanP1 q11EdgeS001G038082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8b5565bea40cec4f : q11EdgeS001G038082E0AtanP2 = N3.frac (15841754510992436858434360746037274571750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanP2_exact : (q11EdgeS001G038082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G038082E0AtanP2 = N3.frac (15841754510992436858434360746037274571750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b5565bea40cec4f
  have hBridge2 : q11EdgeS001G038082E0AtanP1 = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e7b18a917346dba5
  have hBridge3 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge10 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3980170161060006346225 : Int) * (3980170161060006346225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15841754510992436858434360746037274571750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E0AtanP1 * (q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (15841754510992436858434360746037274571750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15841754510992436858434360746037274571750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15841754510992436858434360746037274571750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082E0AtanP1 * (q11EdgeS001G038082E0AtanDown ^ 2)) = q11EdgeS001G038082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E0AtanDown ^ 2) 1 q11EdgeS001G038082E0AtanP1 q11EdgeS001G038082E0AtanP2 q11EdgeS001G038082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d256a3fa2dbd1cc4 : q11EdgeS001G038082E0AtanP3 = N3.frac (63052878603489849486615091552970922806609153152808481608110140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanP3_exact : (q11EdgeS001G038082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G038082E0AtanP3 = N3.frac (63052878603489849486615091552970922806609153152808481608110140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d256a3fa2dbd1cc4
  have hBridge2 : q11EdgeS001G038082E0AtanP2 = N3.frac (15841754510992436858434360746037274571750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b5565bea40cec4f
  have hBridge3 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge10 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15841754510992436858434360746037274571750625 : Int) * (3980170161060006346225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (63052878603489849486615091552970922806609153152808481608110140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E0AtanP2 * (q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (63052878603489849486615091552970922806609153152808481608110140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63052878603489849486615091552970922806609153152808481608110140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (63052878603489849486615091552970922806609153152808481608110140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082E0AtanP2 * (q11EdgeS001G038082E0AtanDown ^ 2)) = q11EdgeS001G038082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E0AtanDown ^ 2) 2 q11EdgeS001G038082E0AtanP2 q11EdgeS001G038082E0AtanP3 q11EdgeS001G038082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fa8b08ae1244c357 : q11EdgeS001G038082E0AtanP4 = N3.frac (250961185986549222256970462692984981542537771089578529406658753395631692491277187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanP4_exact : (q11EdgeS001G038082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G038082E0AtanP4 = N3.frac (250961185986549222256970462692984981542537771089578529406658753395631692491277187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa8b08ae1244c357
  have hBridge2 : q11EdgeS001G038082E0AtanP3 = N3.frac (63052878603489849486615091552970922806609153152808481608110140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d256a3fa2dbd1cc4
  have hBridge3 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge10 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63052878603489849486615091552970922806609153152808481608110140625 : Int) * (3980170161060006346225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (250961185986549222256970462692984981542537771089578529406658753395631692491277187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E0AtanP3 * (q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (250961185986549222256970462692984981542537771089578529406658753395631692491277187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250961185986549222256970462692984981542537771089578529406658753395631692491277187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (250961185986549222256970462692984981542537771089578529406658753395631692491277187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082E0AtanP3 * (q11EdgeS001G038082E0AtanDown ^ 2)) = q11EdgeS001G038082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E0AtanDown ^ 2) 3 q11EdgeS001G038082E0AtanP3 q11EdgeS001G038082E0AtanP4 q11EdgeS001G038082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_416c0f5a6a045c82 : q11EdgeS001G038082E0AtanP5 = N3.frac (998868224047893825600296400692738773060698291387355676867785249699652999176394385764470468369634221181640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanP5_exact : (q11EdgeS001G038082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G038082E0AtanP5 = N3.frac (998868224047893825600296400692738773060698291387355676867785249699652999176394385764470468369634221181640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_416c0f5a6a045c82
  have hBridge2 : q11EdgeS001G038082E0AtanP4 = N3.frac (250961185986549222256970462692984981542537771089578529406658753395631692491277187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa8b08ae1244c357
  have hBridge3 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge10 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250961185986549222256970462692984981542537771089578529406658753395631692491277187890625 : Int) * (3980170161060006346225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (998868224047893825600296400692738773060698291387355676867785249699652999176394385764470468369634221181640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E0AtanP4 * (q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (998868224047893825600296400692738773060698291387355676867785249699652999176394385764470468369634221181640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (998868224047893825600296400692738773060698291387355676867785249699652999176394385764470468369634221181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (998868224047893825600296400692738773060698291387355676867785249699652999176394385764470468369634221181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082E0AtanP4 * (q11EdgeS001G038082E0AtanDown ^ 2)) = q11EdgeS001G038082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E0AtanDown ^ 2) 4 q11EdgeS001G038082E0AtanP4 q11EdgeS001G038082E0AtanP5 q11EdgeS001G038082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d8f43bda8ea0724 : q11EdgeS001G038082E0AtanP6 = N3.frac (3975665500186428072035806434673949748186531793863398322376372393343840624618467964918606893529841471860416359003224380957275390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanP6_exact : (q11EdgeS001G038082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G038082E0AtanP6 = N3.frac (3975665500186428072035806434673949748186531793863398322376372393343840624618467964918606893529841471860416359003224380957275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5d8f43bda8ea0724
  have hBridge2 : q11EdgeS001G038082E0AtanP5 = N3.frac (998868224047893825600296400692738773060698291387355676867785249699652999176394385764470468369634221181640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_416c0f5a6a045c82
  have hBridge3 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63088589785 : Int) * (63088589785 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3980170161060006346225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E0AtanDown ^ 2) = (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanDown) := pow_two q11EdgeS001G038082E0AtanDown
  have hBridge10 : (q11EdgeS001G038082E0AtanDown ^ 2) = N3.frac (3980170161060006346225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (998868224047893825600296400692738773060698291387355676867785249699652999176394385764470468369634221181640625 : Int) * (3980170161060006346225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3975665500186428072035806434673949748186531793863398322376372393343840624618467964918606893529841471860416359003224380957275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E0AtanP5 * (q11EdgeS001G038082E0AtanDown ^ 2)) = N3.frac (3975665500186428072035806434673949748186531793863398322376372393343840624618467964918606893529841471860416359003224380957275390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3975665500186428072035806434673949748186531793863398322376372393343840624618467964918606893529841471860416359003224380957275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3975665500186428072035806434673949748186531793863398322376372393343840624618467964918606893529841471860416359003224380957275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082E0AtanP5 * (q11EdgeS001G038082E0AtanDown ^ 2)) = q11EdgeS001G038082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E0AtanDown ^ 2) 5 q11EdgeS001G038082E0AtanP5 q11EdgeS001G038082E0AtanP6 q11EdgeS001G038082E0AtanP5_exact hBridge19
def q11EdgeS001G038082E0AtanSeries : QI := ⟨((136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255 : Rat) / (693 * 2 ^ 520)), ((136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS001G038082E0AtanShifted : QI := ⟨((136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255 : Rat) / (693 * 2 ^ 520)), ((136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS001G038082E0AtanPositive : QI := ⟨((343326935864477881028750421965869985235566966092745724607348564674575203832148267236002828862098695027226156833289782053284139469656065833385426399615347196617483626043682639 : Rat) / (66089630126953125 * 2 ^ 520)), ((343326935864684198787161852693869989116283593452018512887090396677421980522749555790481212867277706911775388722054740986545091931671745731988249748716956804182723008216682673 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS001G038082E0AtanValue : QI := ⟨((832044667939 : Rat) / 549755813888), ((208011166985 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_8431bf4c83a02187 : q11EdgeS001G038082E0AtanSeries.lo = N3.frac (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6369732c743ab0c : q11EdgeS001G038082E0AtanSeries.hi = N3.frac (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanSeries_exact : atser q11EdgeS001G038082E0AtanRatio = q11EdgeS001G038082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082E0AtanRatio q11EdgeS001G038082E0AtanDown q11EdgeS001G038082E0AtanUp q11EdgeS001G038082E0AtanH0 q11EdgeS001G038082E0AtanP6 q11EdgeS001G038082E0AtanSeries
    q11EdgeS001G038082E0AtanDown_exact q11EdgeS001G038082E0AtanUp_exact q11EdgeS001G038082E0AtanH0_exact q11EdgeS001G038082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E0AtanDown = N3.frac (63088589785) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082E0AtanUp = N3.frac (31544294893) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082E0AtanH0 = N3.frac (1787539168101828179021215272291646222755712478901554751229288977536307146946044915649654665110241484612920230598200556532593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75126b34cc4f357f
  have hBridge7 : q11EdgeS001G038082E0AtanP6 = N3.frac (3975665500186428072035806434673949748186531793863398322376372393343840624618467964918606893529841471860416359003224380957275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5d8f43bda8ea0724
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (63088589785 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63088589785 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (63088589785 : Int) * (1787539168101828179021215272291646222755712478901554751229288977536307146946044915649654665110241484612920230598200556532593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (112773325300996395094822993125784745429779876846825655099022336781010161537442743211605989944051576825033913939137480070243461759362505 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanH0) = N3.frac (112773325300996395094822993125784745429779876846825655099022336781010161537442743211605989944051576825033913939137480070243461759362505) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63088589785 : Int) * (3975665500186428072035806434673949748186531793863398322376372393343840624618467964918606893529841471860416359003224380957275390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (250819129863638401661075421988808215889044152004908117086460144300068225622972697573913761219577339274282428452457714462524112730416259765625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanP6) = N3.frac (250819129863638401661075421988808215889044152004908117086460144300068225622972697573913761219577339274282428452457714462524112730416259765625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (250819129863638401661075421988808215889044152004908117086460144300068225622972697573913761219577339274282428452457714462524112730416259765625 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19293779220279877050851955537600631991464934769608316698958472638466786586382515197993366247659795328790956034804439574040316363878173828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanP6) / (13 : Rat)) = N3.frac (19293779220279877050851955537600631991464934769608316698958472638466786586382515197993366247659795328790956034804439574040316363878173828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((112773325300996395094822993125784745429779876846825655099022336781010161537442743211605989944051576825033913939137480070243461759362505 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (19293779220279877050851955537600631991464934769608316698958472638466786586382515197993366247659795328790956034804439574040316363878173828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanH0) - ((q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanP6) / (13 : Rat))) = N3.frac (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((112773325300996395094822993125784745429779876846825655099022336781010161537442743211605989944051576825033913939137480070243461759362505 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (19293779220279877050851955537600631991464934769608316698958472638466786586382515197993366247659795328790956034804439574040316363878173828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (136334584720174277685268000740440627870398810342905861822803311158544946440666098130212201227810012343812152171984160462042091514208672091097645233674909221505 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanH0) + ((q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanP6) / (13 : Rat))) = N3.frac (136334584720174277685268000740440627870398810342905861822803311158544946440666098130212201227810012343812152171984160462042091514208672091097645233674909221505) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31544294893 : Int) * 1099511627776 - (63088589785 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G038082E0AtanUp - q11EdgeS001G038082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((136334584720174277685268000740440627870398810342905861822803311158544946440666098130212201227810012343812152171984160462042091514208672091097645233674909221505 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanH0) + ((q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G038082E0AtanUp - q11EdgeS001G038082E0AtanDown)) = N3.frac (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082E0AtanSeries.lo = N3.frac (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8431bf4c83a02187
  have hBridge52 : q11EdgeS001G038082E0AtanSeries.hi = N3.frac (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6369732c743ab0c
  have hInt53 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanH0) - ((q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanP6) / (13 : Rat))) = q11EdgeS001G038082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanH0) + ((q11EdgeS001G038082E0AtanDown * q11EdgeS001G038082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G038082E0AtanUp - q11EdgeS001G038082E0AtanDown)) = q11EdgeS001G038082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d34a4e7a9c851502 : q11EdgeS001G038082E0AtanShifted.lo = N3.frac (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cda21d89085a8be9 : q11EdgeS001G038082E0AtanShifted.hi = N3.frac (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanShifted_exact : atanS q11EdgeS001G038082E0AtanReduced = q11EdgeS001G038082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082E0AtanReduced q11EdgeS001G038082E0AtanRatio q11EdgeS001G038082E0AtanIndex q11EdgeS001G038082E0AtanSeries q11EdgeS001G038082E0AtanShifted
    q11EdgeS001G038082E0AtanIndex_exact q11EdgeS001G038082E0AtanRatio_exact q11EdgeS001G038082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E0AtanSeries.lo = N3.frac (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8431bf4c83a02187
  have hBridge5 : q11EdgeS001G038082E0AtanSeries.hi = N3.frac (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6369732c743ab0c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082E0AtanSeries.lo) = N3.frac (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082E0AtanSeries.hi) = N3.frac (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082E0AtanShifted.lo = N3.frac (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d34a4e7a9c851502
  have hBridge17 : q11EdgeS001G038082E0AtanShifted.hi = N3.frac (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cda21d89085a8be9
  have hInt18 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082E0AtanSeries.lo) = q11EdgeS001G038082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082E0AtanSeries.hi) = q11EdgeS001G038082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_35af2743ece7da44 : q11EdgeS001G038082E0AtanPositive.lo = N3.frac (343326935864477881028750421965869985235566966092745724607348564674575203832148267236002828862098695027226156833289782053284139469656065833385426399615347196617483626043682639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_beb91a51269aed9f : q11EdgeS001G038082E0AtanPositive.hi = N3.frac (343326935864684198787161852693869989116283593452018512887090396677421980522749555790481212867277706911775388722054740986545091931671745731988249748716956804182723008216682673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E0AtanPositive_exact : atanP q11EdgeS001G038082E0AtanMagnitude = q11EdgeS001G038082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082E0AtanMagnitude q11EdgeS001G038082E0AtanReduced q11EdgeS001G038082E0AtanShifted q11EdgeS001G038082E0AtanPositive
    q11EdgeS001G038082E0AtanReduced_exact q11EdgeS001G038082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E0AtanMagnitude = N3.frac (3007317740527880908441) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (1 : Int) * 172556097175000000000 < (3007317740527880908441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2834761643352880908440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082E0AtanShifted.lo = N3.frac (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d34a4e7a9c851502
  have hBridge24 : q11EdgeS001G038082E0AtanShifted.hi = N3.frac (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cda21d89085a8be9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (136334584722337649430636983356788074750645474592789640335670136166090342213686480745214298802553384473235152107997920525309226303875217538243392015392168313473 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (343326935864477881028750421965869985235566966092745724607348564674575203832148267236002828862098695027226156833289782053284139469656065833385426399615347196617483626043682639 : Int) * 100000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082E0AtanShifted.hi) = N3.frac (343326935864477881028750421965869985235566966092745724607348564674575203832148267236002828862098695027226156833289782053284139469656065833385426399615347196617483626043682639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (136334584720174250944090001432531035389588435228429921652403720481418001684223021215245992501643947925006532915507834757777027275255422471219164898525983440255 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (343326935864684198787161852693869989116283593452018512887090396677421980522749555790481212867277706911775388722054740986545091931671745731988249748716956804182723008216682673 : Int) * 200000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082E0AtanShifted.lo) = N3.frac (343326935864684198787161852693869989116283593452018512887090396677421980522749555790481212867277706911775388722054740986545091931671745731988249748716956804182723008216682673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082E0AtanPositive.lo = N3.frac (343326935864477881028750421965869985235566966092745724607348564674575203832148267236002828862098695027226156833289782053284139469656065833385426399615347196617483626043682639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35af2743ece7da44
  have hBridge46 : q11EdgeS001G038082E0AtanPositive.hi = N3.frac (343326935864684198787161852693869989116283593452018512887090396677421980522749555790481212867277706911775388722054740986545091931671745731988249748716956804182723008216682673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_beb91a51269aed9f
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (343326935864477881028750421965869985235566966092745724607348564674575203832148267236002828862098695027226156833289782053284139469656065833385426399615347196617483626043682639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (343326935864477881028750421965869985235566966092745724607348564674575203832148267236002828862098695027226156833289782053284139469656065833385426399615347196617483626043682639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082E0AtanShifted.hi) = q11EdgeS001G038082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (343326935864684198787161852693869989116283593452018512887090396677421980522749555790481212867277706911775388722054740986545091931671745731988249748716956804182723008216682673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (343326935864684198787161852693869989116283593452018512887090396677421980522749555790481212867277706911775388722054740986545091931671745731988249748716956804182723008216682673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082E0AtanShifted.lo) = q11EdgeS001G038082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082E0AtanValue_exact : atanI q11EdgeS001G038082E0AtanArgument = q11EdgeS001G038082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082E0AtanArgument q11EdgeS001G038082E0AtanMagnitude q11EdgeS001G038082E0AtanPositive q11EdgeS001G038082E0AtanValue
    q11EdgeS001G038082E0AtanMagnitude_exact q11EdgeS001G038082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E0AtanArgument = N3.frac (3007317740527880908441) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (0 : Int) * 172556097175000000000 ≤ (3007317740527880908441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007317740527880908441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082E0AtanPositive.lo = N3.frac (343326935864477881028750421965869985235566966092745724607348564674575203832148267236002828862098695027226156833289782053284139469656065833385426399615347196617483626043682639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35af2743ece7da44
  have hBridge10 : q11EdgeS001G038082E0AtanPositive.hi = N3.frac (343326935864684198787161852693869989116283593452018512887090396677421980522749555790481212867277706911775388722054740986545091931671745731988249748716956804182723008216682673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_beb91a51269aed9f
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1664089335878 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (343326935864477881028750421965869985235566966092745724607348564674575203832148267236002828862098695027226156833289782053284139469656065833385426399615347196617483626043682639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 210510196546499204327548960873554506140153764285387338931686959081272316624783764126997991560311516628629064036790364544221966536545822367461303123941272492316365288441380864 rfl
  have hInt13 : (343326935864477881028750421965869985235566966092745724607348564674575203832148267236002828862098695027226156833289782053284139469656065833385426399615347196617483626043682639 : Int) * 1099511627776 < ((1664089335878 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16335772580703427264365085116598115108459529505397050979505132727789755466060182526412625837873641461927383173249548376716789342084035371134363838002484307683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS001G038082E0AtanPositive.lo) = N3.frac (1664089335878) 1099511627776 := root129_rdn_cert (1664089335878 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1664089335880 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (343326935864684198787161852693869989116283593452018512887090396677421980522749555790481212867277706911775388722054740986545091931671745731988249748716956804182723008216682673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 210513001809344288403983882704457770074380279575759499510884572270007343271545869613965145614101696564519579806292840914298226006068893308956322997734432900452188709084725247 rfl
  have hInt17 : (343326935864684198787161852693869989116283593452018512887090396677421980522749555790481212867277706911775388722054740986545091931671745731988249748716956804182723008216682673 : Int) * 1099511627776 ≤ (1664089335880 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16332967317858343187930163285694851174233014215024890400307519539054728819298077039445471784083461526036867403747072006640529872560964429639343964209323899547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS001G038082E0AtanPositive.hi) = N3.frac (1664089335880) 1099511627776 := root129_rup_cert (1664089335880 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082E0AtanValue.lo = N3.frac (832044667939) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G038082E0AtanValue.hi = N3.frac (208011166985) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664089335878 : Int) * 549755813888 = (832044667939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082E0AtanPositive.lo) = q11EdgeS001G038082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664089335880 : Int) * 137438953472 = (208011166985 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082E0AtanPositive.hi) = q11EdgeS001G038082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082E0 : EV := ⟨⟨((-49072824067 : Rat) / 549755813888), ((-49072823917 : Rat) / 549755813888)⟩, ⟨((1926171054607 : Rat) / 2199023255552), ((240771381857 : Rat) / 274877906944)⟩, ⟨((832044667939 : Rat) / 549755813888), ((208011166985 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G038082E0AtU_exact : edge q11EdgeS001G038082E0U q11EdgeS001G038082Y = q11EdgeS001G038082E0 := by
  refine q11Edge082_exact q11EdgeS001G038082E0U q11EdgeS001G038082Y q11EdgeS001G038082E0LogArgument q11EdgeS001G038082E0AtanArgument q11EdgeS001G038082E0LogValue q11EdgeS001G038082E0AtanValue q11EdgeS001G038082E0
    q11EdgeS001G038082E0LogArgument_exact q11EdgeS001G038082E0AtanArgument_exact q11EdgeS001G038082E0LogValue_exact q11EdgeS001G038082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E0U = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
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
  have hInt18 : (0 : Int) * 1254542340027424045000 ≤ (3007317740527880908441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007317740527880908441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082E0LogValue.lo = N3.frac (1926171054607) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G038082E0LogValue.hi = N3.frac (240771381857) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1926171054607 : Int) * (2199023255552 : Int) = (1926171054607 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.lo) = N3.frac (1926171054607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (240771381857 : Int) * (274877906944 : Int) = (240771381857 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.hi) = N3.frac (240771381857) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082E0AtanValue.lo = N3.frac (832044667939) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G038082E0AtanValue.hi = N3.frac (208011166985) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1926171054607 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-272852200945 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.lo) - (1 : Rat)) = N3.frac (-272852200945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (551753556158986036879260909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007317740527880908441 : Int) * (-272852200945 : Int) * (551753556158986036879260909568000 : Int) = (-164110652888795346400994575735349 : Int) * 1254542340027424045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.lo) - (1 : Rat))) = N3.frac (-164110652888795346400994575735349) (551753556158986036879260909568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (832044667939 : Int) * (2155287328746039206559612928 : Int) = (448669939296320909288515625 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082E0AtanValue.lo) = N3.frac (448669939296320909288515625) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (551753556158986036879260909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (551753556158986036879260909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-164110652888795346400994575735349 : Int) * 2155287328746039206559612928 + (448669939296320909288515625 : Int) * 551753556158986036879260909568000) * (551753556158986036879260909568000 : Int) = (-49251148428937193623134575735349 : Int) * 551753556158986036879260909568000 * 2155287328746039206559612928 := rfl
  have hBridge57 : ((q11EdgeS001G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082E0AtanValue.lo)) = N3.frac (-49251148428937193623134575735349) (551753556158986036879260909568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((240771381857 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-34106525087 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.hi) - (1 : Rat)) = N3.frac (-34106525087) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007317740527880908441 : Int) * (-34106525087 : Int) * (344845972599366273049538068480000 : Int) = (-102569157961894326826691316559367 : Int) * 1254542340027424045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.hi) - (1 : Rat))) = N3.frac (-102569157961894326826691316559367) (344845972599366273049538068480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538821832186509801639903232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (208011166985 : Int) * (538821832186509801639903232 : Int) = (112167484824215036773046875 : Int) * 250908468005484809 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082E0AtanValue.hi) = N3.frac (112167484824215036773046875) (538821832186509801639903232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538821832186509801639903232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-102569157961894326826691316559367 : Int) * 538821832186509801639903232 + (112167484824215036773046875 : Int) * 344845972599366273049538068480000) * (344845972599366273049538068480000 : Int) = (-30781967674396703291941316559367 : Int) * 344845972599366273049538068480000 * 538821832186509801639903232 := rfl
  have hBridge77 : ((q11EdgeS001G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082E0AtanValue.hi)) = N3.frac (-30781967674396703291941316559367) (344845972599366273049538068480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (551753556158986036879260909568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-98145648134 : Int) * 551753556158986036879260909568000 ≤ (-49251148428937193623134575735349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524933315529104214160990772658176 rfl
  have hInt80 : (-49251148428937193623134575735349 : Int) * 1099511627776 < ((-98145648134 : Int)+1) * 551753556158986036879260909568000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26820240629881822718270136909823 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082E0AtanValue.lo))) = N3.frac (-98145648134) 1099511627776 := root129_rdn_cert (-98145648134 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344845972599366273049538068480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-98145647834 : Int)-1) * 344845972599366273049538068480000 < (-30781967674396703291941316559367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231329383605920065206079830622207 rfl
  have hInt84 : (-30781967674396703291941316559367 : Int) * 1099511627776 ≤ (-98145647834 : Int) * 344845972599366273049538068480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113516588993446207843458237857792 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082E0AtanValue.hi))) = N3.frac (-98145647834) 1099511627776 := root129_rup_cert (-98145647834 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082E0.g.lo = N3.frac (-49072824067) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-98145648134 : Int) * 549755813888 = (-49072824067 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082E0AtanValue.lo))) = q11EdgeS001G038082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082E0.g.hi = N3.frac (-49072823917) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-98145647834 : Int) * 549755813888 = (-49072823917 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082E0AtanValue.hi))) = q11EdgeS001G038082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082E0.l.lo = N3.frac (1926171054607) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1926171054607 : Int) * 2199023255552 = (1926171054607 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.lo) = q11EdgeS001G038082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082E0.l.hi = N3.frac (240771381857) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (240771381857 : Int) * 274877906944 = (240771381857 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E0LogValue.hi) = q11EdgeS001G038082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082E0.a.lo = N3.frac (832044667939) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (832044667939 : Int) * 549755813888 = (832044667939 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G038082E0AtanValue.lo = q11EdgeS001G038082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082E0.a.hi = N3.frac (208011166985) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (208011166985 : Int) * 137438953472 = (208011166985 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G038082E0AtanValue.hi = q11EdgeS001G038082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082E0_exact : edge (q11EdgeS001G038082X) q11EdgeS001G038082Y = q11EdgeS001G038082E0 := by
  rw [q11EdgeS001G038082E0U_exact]
  exact q11EdgeS001G038082E0AtU_exact

end Li2Lean.P0.Q11Data
end
