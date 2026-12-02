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
def q11EdgeS001G038082F00U : Rat := ((3634588910541592930941 : Rat) / 1254542340027424045000)
def q11EdgeS001G038082F00LogArgument : Rat := ((13240012155304191464339056831465262795145481 : Rat) / 1573876482921484851173882678244162025000000)
def q11EdgeS001G038082F00AtanArgument : Rat := ((519226987220227561563 : Rat) / 24650871025000000000)
theorem q11EdgeS001G038082F00U_exact : q11EdgeS001G038082X + frequencyEdge 0 = q11EdgeS001G038082F00U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 2 + (1 : Int) * 1254542340027424045000) * (1254542340027424045000 : Int) = (3634588910541592930941 : Int) * 1254542340027424045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G038082X + frequencyEdge 0) = N3.frac (3634588910541592930941) (1254542340027424045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082F00U = N3.frac (3634588910541592930941) (1254542340027424045000) := rfl
  have hInt9 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3634588910541592930941 : Int) * 1254542340027424045000 = (3634588910541592930941 : Int) * 1254542340027424045000 := rfl
  have hBridge12 : (q11EdgeS001G038082X + frequencyEdge 0) = q11EdgeS001G038082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082F00LogArgument_exact : q11EdgeS001G038082F00U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082F00LogArgument := by
  have hBridge1 : q11EdgeS001G038082F00U = N3.frac (3634588910541592930941) (1254542340027424045000) := rfl
  have hInt2 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3634588910541592930941 : Int) * (3634588910541592930941 : Int) * (1573876482921484851173882678244162025000000 : Int) = (13210236548631923421358431831465262795145481 : Int) * 1254542340027424045000 * 1254542340027424045000 := rfl
  have hBridge6 : (q11EdgeS001G038082F00U * q11EdgeS001G038082F00U) = N3.frac (13210236548631923421358431831465262795145481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00U ^ 2) = (q11EdgeS001G038082F00U * q11EdgeS001G038082F00U) := pow_two q11EdgeS001G038082F00U
  have hBridge8 : (q11EdgeS001G038082F00U ^ 2) = N3.frac (13210236548631923421358431831465262795145481) (1573876482921484851173882678244162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13210236548631923421358431831465262795145481 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 1573876482921484851173882678244162025000000) * (1573876482921484851173882678244162025000000 : Int) = (13240012155304191464339056831465262795145481 : Int) * 1573876482921484851173882678244162025000000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082F00U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (13240012155304191464339056831465262795145481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082F00LogArgument = N3.frac (13240012155304191464339056831465262795145481) (1573876482921484851173882678244162025000000) := rfl
  have hInt23 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13240012155304191464339056831465262795145481 : Int) * 1573876482921484851173882678244162025000000 = (13240012155304191464339056831465262795145481 : Int) * 1573876482921484851173882678244162025000000 := rfl
  have hBridge26 : ((q11EdgeS001G038082F00U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082F00AtanArgument_exact : q11EdgeS001G038082F00U / q11EdgeS001G038082Y = q11EdgeS001G038082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G038082F00U = N3.frac (3634588910541592930941) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24650871025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3634588910541592930941 : Int) * 250908468005484809 * (24650871025000000000 : Int) = (519226987220227561563 : Int) * 1254542340027424045000 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082F00U / q11EdgeS001G038082Y) = N3.frac (519226987220227561563) (24650871025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082F00AtanArgument = N3.frac (519226987220227561563) (24650871025000000000) := rfl
  have hInt10 : (24650871025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24650871025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (519226987220227561563 : Int) * 24650871025000000000 = (519226987220227561563 : Int) * 24650871025000000000 := rfl
  have hBridge13 : (q11EdgeS001G038082F00U / q11EdgeS001G038082Y) = q11EdgeS001G038082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082F00LogK : Int := 3
def q11EdgeS001G038082F00LogDown : Rat := ((289046414113 : Rat) / 274877906944)
def q11EdgeS001G038082F00LogUp : Rat := ((1156185656453 : Rat) / 1099511627776)
def q11EdgeS001G038082F00LogY : Rat := ((14168507169 : Rat) / 563924321057)
theorem q11EdgeS001G038082F00LogK_exact : logRed q11EdgeS001G038082F00LogArgument = q11EdgeS001G038082F00LogK := by
  have hBridge1 : q11EdgeS001G038082F00LogArgument = N3.frac (13240012155304191464339056831465262795145481) (1573876482921484851173882678244162025000000) := rfl
  have hInt2 : (1573876482921484851173882678244162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-56995756231684716903980498663315073947079 : Int) * 13240012155304191464339056831465262795145481 + (479468696239427720407947015514173462256108 : Int) * 1573876482921484851173882678244162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082F00LogArgument.num = (13240012155304191464339056831465262795145481 : Int) ∧ q11EdgeS001G038082F00LogArgument.den = (1573876482921484851173882678244162025000000 : Nat) := N3.canonical hInt2 (-56995756231684716903980498663315073947079) (479468696239427720407947015514173462256108) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13240012155304191464339056831465262795145481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13240012155304191464339056831465262795145481 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13240012155304191464339056831465262795145481 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1573876482921484851173882678244162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573876482921484851173882678244162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573876482921484851173882678244162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12591011863371878809391061425953296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13240012155304191464339056831465262795145481 : Int) * 1 * (12591011863371878809391061425953296200000000 : Int) = (13240012155304191464339056831465262795145481 : Int) * 1573876482921484851173882678244162025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082F00LogArgument / pow2z (3 : Int)) = N3.frac (13240012155304191464339056831465262795145481) (12591011863371878809391061425953296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12591011863371878809391061425953296200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12591011863371878809391061425953296199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13240012155304191464339056831465262795145481 : Int) * 3 ≤ (4 : Int) * 12591011863371878809391061425953296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10644010987574940844547075209417396414563557 rfl
  have hBridge42 : (q11EdgeS001G038082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12591011863371878809391061425953296200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12591011863371878809391061425953296199999999 rfl
  have hInt45 : (2 : Int) * 12591011863371878809391061425953296200000000 ≤ (13240012155304191464339056831465262795145481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14538012739168816774235047642489195985436443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G038082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G038082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13240012155304191464339056831465262795145481 : Int) - (Nat.log2 1573876482921484851173882678244162025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G038082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G038082F00LogDown_exact : rdn (q11EdgeS001G038082F00LogArgument / pow2z q11EdgeS001G038082F00LogK) = q11EdgeS001G038082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G038082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G038082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F00LogArgument = N3.frac (13240012155304191464339056831465262795145481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12591011863371878809391061425953296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13240012155304191464339056831465262795145481 : Int) * 1 * (12591011863371878809391061425953296200000000 : Int) = (13240012155304191464339056831465262795145481 : Int) * 1573876482921484851173882678244162025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F00LogArgument / pow2z q11EdgeS001G038082F00LogK) = N3.frac (13240012155304191464339056831465262795145481) (12591011863371878809391061425953296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12591011863371878809391061425953296200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1156185656452 : Int) * 12591011863371878809391061425953296200000000 ≤ (13240012155304191464339056831465262795145481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5002233958608895590077034199822362640480256 rfl
  have hInt18 : (13240012155304191464339056831465262795145481 : Int) * 1099511627776 < ((1156185656452 : Int)+1) * 12591011863371878809391061425953296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7588777904762983219314027226130933559519743 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082F00LogArgument / pow2z q11EdgeS001G038082F00LogK)) = N3.frac (1156185656452) 1099511627776 := root129_rdn_cert (1156185656452 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082F00LogDown = N3.frac (289046414113) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156185656452 : Int) * 274877906944 = (289046414113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082F00LogArgument / pow2z q11EdgeS001G038082F00LogK)) = q11EdgeS001G038082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082F00LogUp_exact : rup (q11EdgeS001G038082F00LogArgument / pow2z q11EdgeS001G038082F00LogK) = q11EdgeS001G038082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G038082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G038082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F00LogArgument = N3.frac (13240012155304191464339056831465262795145481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12591011863371878809391061425953296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13240012155304191464339056831465262795145481 : Int) * 1 * (12591011863371878809391061425953296200000000 : Int) = (13240012155304191464339056831465262795145481 : Int) * 1573876482921484851173882678244162025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F00LogArgument / pow2z q11EdgeS001G038082F00LogK) = N3.frac (13240012155304191464339056831465262795145481) (12591011863371878809391061425953296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12591011863371878809391061425953296200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1156185656453 : Int)-1) * 12591011863371878809391061425953296200000000 < (13240012155304191464339056831465262795145481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002233958608895590077034199822362640480255 rfl
  have hInt18 : (13240012155304191464339056831465262795145481 : Int) * 1099511627776 ≤ (1156185656453 : Int) * 12591011863371878809391061425953296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7588777904762983219314027226130933559519744 rfl
  have hBridge19 : (rup (q11EdgeS001G038082F00LogArgument / pow2z q11EdgeS001G038082F00LogK)) = N3.frac (1156185656453) 1099511627776 := root129_rup_cert (1156185656453 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082F00LogUp = N3.frac (1156185656453) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156185656453 : Int) * 1099511627776 = (1156185656453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082F00LogArgument / pow2z q11EdgeS001G038082F00LogK)) = q11EdgeS001G038082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082F00LogY_exact : logCoordinate q11EdgeS001G038082F00LogDown = q11EdgeS001G038082F00LogY := by
  have hBridge1 : q11EdgeS001G038082F00LogDown = N3.frac (289046414113) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((289046414113 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (14168507169 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082F00LogDown - (1 : Rat)) = N3.frac (14168507169) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((289046414113 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (563924321057 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082F00LogDown + (1 : Rat)) = N3.frac (563924321057) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14168507169 : Int) * 274877906944 * (563924321057 : Int) = (14168507169 : Int) * 274877906944 * (563924321057 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082F00LogDown - (1 : Rat)) / (q11EdgeS001G038082F00LogDown + (1 : Rat))) = N3.frac (14168507169) (563924321057) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082F00LogDown = ((q11EdgeS001G038082F00LogDown - (1 : Rat)) / (q11EdgeS001G038082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082F00LogDown = N3.frac (14168507169) (563924321057) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt23 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14168507169 : Int) * 563924321057 = (14168507169 : Int) * 563924321057 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082F00LogDown = q11EdgeS001G038082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082F00LogH0 : Rat := ((1252449984851580970508395766434667098907546274134201801687403376149645366543459661729705294865130357867763372099312531468 : Rat) / 1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865)
def q11EdgeS001G038082F00LogH1 : Rat := ((3939053380877327584309510025915588115244529792040909932186951456838712726981334340319681840011169 : Rat) / 11812684017181647396096652445423550745267764446231982390043155001405253137411711618694973370081155)
def q11EdgeS001G038082F00LogH2 : Rat := ((2477487955765491307906040043233464427620256728882848741670633341366398048 : Rat) / 12381854080578385697853477575329401438592961862291023047110913496173260865)
def q11EdgeS001G038082F00LogH3 : Rat := ((1112984902781841877226785403292870607359592341175 : Rat) / 7787069064900635426577295670960471815605288336077)
def q11EdgeS001G038082F00LogH4 : Rat := ((3499923758034164589120788 : Rat) / 31483053348080242946127651)
def q11EdgeS001G038082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082F00LogP1 : Rat := ((200746595398004394561 : Rat) / 318010639879598413597249)
def q11EdgeS001G038082F00LogP2 : Rat := ((40299195563890079164722037679868166382721 : Rat) / 101130767076631628916588255467019114488380368001)
def q11EdgeS001G038082F00LogP3 : Rat := ((8089926306729295278299801137604789646854866284447085016780481 : Rat) / 32160659949554248565853188507349094645696004837119540382106268821229249)
def q11EdgeS001G038082F00LogP4 : Rat := ((1624025163096657835621162414913196330516460218873285828172173105957204865847363841 : Rat) / 10227432049507919823460305147552857788110618568166218519517883118099786266157326076792184736001)
def q11EdgeS001G038082F00LogP5 : Rat := ((326017522332342868171132646524778790224249363288297464324822496389850326840474305814294666775088468801 : Rat) / 3252432210389126224540206102891753774398252746655391331704132941512070856627715089965204611247842981266359107804861249)
def q11EdgeS001G038082F00LogP6 : Rat := ((65446907648310695750050175958305811583453549198700112566590662514734719992297312636759300797453751884634810977354542591361 : Rat) / 1034308048390862681908557848757248556903965081940846306126847603619301017693458101888208738188265544884693013934734987332431690082943413104001)
theorem q11EdgeS001G038082F00LogH6_exact : hsum (q11EdgeS001G038082F00LogY ^ 2) 6 0 = q11EdgeS001G038082F00LogH6 := by
  have hBridge1 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt2 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge6 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge8 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082F00LogH5_exact : hsum (q11EdgeS001G038082F00LogY ^ 2) 5 1 = q11EdgeS001G038082F00LogH5 := by
  have hBridge1 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt2 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge6 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge8 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (200746595398004394561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 318010639879598413597249 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH6)) = q11EdgeS001G038082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F00LogY ^ 2) 5 0 q11EdgeS001G038082F00LogH6 q11EdgeS001G038082F00LogH5 q11EdgeS001G038082F00LogH6_exact hBridge32
theorem q11EdgeS001G038082F00LogH4_exact : hsum (q11EdgeS001G038082F00LogY ^ 2) 4 2 = q11EdgeS001G038082F00LogH4 := by
  have hBridge1 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt2 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge6 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge8 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F00LogH4 = N3.frac (3499923758034164589120788) (31483053348080242946127651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3498117038675582549569739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (200746595398004394561 : Int) * (1 : Int) * (3498117038675582549569739 : Int) = (200746595398004394561 : Int) * 318010639879598413597249 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH5) = N3.frac (200746595398004394561) (3498117038675582549569739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3498117038675582549569739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31483053348080242946127651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3498117038675582549569739 + (200746595398004394561 : Int) * 9) * (31483053348080242946127651 : Int) = (3499923758034164589120788 : Int) * 9 * 3498117038675582549569739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH5)) = N3.frac (3499923758034164589120788) (31483053348080242946127651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31483053348080242946127651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31483053348080242946127651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3499923758034164589120788 : Int) * 31483053348080242946127651 = (3499923758034164589120788 : Int) * 31483053348080242946127651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH5)) = q11EdgeS001G038082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F00LogY ^ 2) 4 1 q11EdgeS001G038082F00LogH5 q11EdgeS001G038082F00LogH4 q11EdgeS001G038082F00LogH5_exact hBridge32
theorem q11EdgeS001G038082F00LogH3_exact : hsum (q11EdgeS001G038082F00LogY ^ 2) 3 3 = q11EdgeS001G038082F00LogH3 := by
  have hBridge1 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt2 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge6 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge8 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F00LogH3 = N3.frac (1112984902781841877226785403292870607359592341175) (7787069064900635426577295670960471815605288336077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F00LogH4 = N3.frac (3499923758034164589120788) (31483053348080242946127651) := rfl
  have hInt19 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31483053348080242946127651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1112438437842947918082470810137210259372184048011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (200746595398004394561 : Int) * (3499923758034164589120788 : Int) * (1112438437842947918082470810137210259372184048011 : Int) = (78066419841994163473513307951478283915470452 : Int) * 318010639879598413597249 * 31483053348080242946127651 := rfl
  have hBridge23 : ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH4) = N3.frac (78066419841994163473513307951478283915470452) (1112438437842947918082470810137210259372184048011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1112438437842947918082470810137210259372184048011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7787069064900635426577295670960471815605288336077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1112438437842947918082470810137210259372184048011 + (78066419841994163473513307951478283915470452 : Int) * 7) * (7787069064900635426577295670960471815605288336077 : Int) = (1112984902781841877226785403292870607359592341175 : Int) * 7 * 1112438437842947918082470810137210259372184048011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH4)) = N3.frac (1112984902781841877226785403292870607359592341175) (7787069064900635426577295670960471815605288336077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7787069064900635426577295670960471815605288336077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7787069064900635426577295670960471815605288336077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1112984902781841877226785403292870607359592341175 : Int) * 7787069064900635426577295670960471815605288336077 = (1112984902781841877226785403292870607359592341175 : Int) * 7787069064900635426577295670960471815605288336077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH4)) = q11EdgeS001G038082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F00LogY ^ 2) 3 2 q11EdgeS001G038082F00LogH4 q11EdgeS001G038082F00LogH3 q11EdgeS001G038082F00LogH4_exact hBridge32
theorem q11EdgeS001G038082F00LogH2_exact : hsum (q11EdgeS001G038082F00LogY ^ 2) 2 4 = q11EdgeS001G038082F00LogH2 := by
  have hBridge1 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt2 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge6 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge8 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F00LogH2 = N3.frac (2477487955765491307906040043233464427620256728882848741670633341366398048) (12381854080578385697853477575329401438592961862291023047110913496173260865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F00LogH3 = N3.frac (1112984902781841877226785403292870607359592341175) (7787069064900635426577295670960471815605288336077) := rfl
  have hInt19 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7787069064900635426577295670960471815605288336077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2476370816115677139570695515065880287718592372458204609422182699234652173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (200746595398004394561 : Int) * (1112984902781841877226785403292870607359592341175 : Int) * (2476370816115677139570695515065880287718592372458204609422182699234652173 : Int) = (223427929962833667068905633516827980332871284928826449690128426349175 : Int) * 318010639879598413597249 * 7787069064900635426577295670960471815605288336077 := rfl
  have hBridge23 : ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH3) = N3.frac (223427929962833667068905633516827980332871284928826449690128426349175) (2476370816115677139570695515065880287718592372458204609422182699234652173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2476370816115677139570695515065880287718592372458204609422182699234652173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12381854080578385697853477575329401438592961862291023047110913496173260865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2476370816115677139570695515065880287718592372458204609422182699234652173 + (223427929962833667068905633516827980332871284928826449690128426349175 : Int) * 5) * (12381854080578385697853477575329401438592961862291023047110913496173260865 : Int) = (2477487955765491307906040043233464427620256728882848741670633341366398048 : Int) * 5 * 2476370816115677139570695515065880287718592372458204609422182699234652173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH3)) = N3.frac (2477487955765491307906040043233464427620256728882848741670633341366398048) (12381854080578385697853477575329401438592961862291023047110913496173260865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12381854080578385697853477575329401438592961862291023047110913496173260865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12381854080578385697853477575329401438592961862291023047110913496173260865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2477487955765491307906040043233464427620256728882848741670633341366398048 : Int) * 12381854080578385697853477575329401438592961862291023047110913496173260865 = (2477487955765491307906040043233464427620256728882848741670633341366398048 : Int) * 12381854080578385697853477575329401438592961862291023047110913496173260865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH3)) = q11EdgeS001G038082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F00LogY ^ 2) 2 3 q11EdgeS001G038082F00LogH3 q11EdgeS001G038082F00LogH2 q11EdgeS001G038082F00LogH3_exact hBridge32
theorem q11EdgeS001G038082F00LogH1_exact : hsum (q11EdgeS001G038082F00LogY ^ 2) 1 5 = q11EdgeS001G038082F00LogH1 := by
  have hBridge1 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt2 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge6 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge8 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F00LogH1 = N3.frac (3939053380877327584309510025915588115244529792040909932186951456838712726981334340319681840011169) (11812684017181647396096652445423550745267764446231982390043155001405253137411711618694973370081155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F00LogH2 = N3.frac (2477487955765491307906040043233464427620256728882848741670633341366398048) (12381854080578385697853477575329401438592961862291023047110913496173260865) := rfl
  have hInt19 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12381854080578385697853477575329401438592961862291023047110913496173260865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3937561339060549132032217481807850248422588148743994130014385000468417712470570539564991123360385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (200746595398004394561 : Int) * (2477487955765491307906040043233464427620256728882848741670633341366398048 : Int) * (3937561339060549132032217481807850248422588148743994130014385000468417712470570539564991123360385 : Int) = (497347272259484092430848035912622273980547765638600724188818790098338170254600251563572216928 : Int) * 318010639879598413597249 * 12381854080578385697853477575329401438592961862291023047110913496173260865 := rfl
  have hBridge23 : ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH2) = N3.frac (497347272259484092430848035912622273980547765638600724188818790098338170254600251563572216928) (3937561339060549132032217481807850248422588148743994130014385000468417712470570539564991123360385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3937561339060549132032217481807850248422588148743994130014385000468417712470570539564991123360385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11812684017181647396096652445423550745267764446231982390043155001405253137411711618694973370081155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3937561339060549132032217481807850248422588148743994130014385000468417712470570539564991123360385 + (497347272259484092430848035912622273980547765638600724188818790098338170254600251563572216928 : Int) * 3) * (11812684017181647396096652445423550745267764446231982390043155001405253137411711618694973370081155 : Int) = (3939053380877327584309510025915588115244529792040909932186951456838712726981334340319681840011169 : Int) * 3 * 3937561339060549132032217481807850248422588148743994130014385000468417712470570539564991123360385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH2)) = N3.frac (3939053380877327584309510025915588115244529792040909932186951456838712726981334340319681840011169) (11812684017181647396096652445423550745267764446231982390043155001405253137411711618694973370081155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11812684017181647396096652445423550745267764446231982390043155001405253137411711618694973370081155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11812684017181647396096652445423550745267764446231982390043155001405253137411711618694973370081155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3939053380877327584309510025915588115244529792040909932186951456838712726981334340319681840011169 : Int) * 11812684017181647396096652445423550745267764446231982390043155001405253137411711618694973370081155 = (3939053380877327584309510025915588115244529792040909932186951456838712726981334340319681840011169 : Int) * 11812684017181647396096652445423550745267764446231982390043155001405253137411711618694973370081155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH2)) = q11EdgeS001G038082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F00LogY ^ 2) 1 4 q11EdgeS001G038082F00LogH2 q11EdgeS001G038082F00LogH1 q11EdgeS001G038082F00LogH2_exact hBridge32
theorem q11EdgeS001G038082F00LogH0_exact : hsum (q11EdgeS001G038082F00LogY ^ 2) 0 6 = q11EdgeS001G038082F00LogH0 := by
  have hBridge1 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt2 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge6 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge8 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F00LogH0 = N3.frac (1252449984851580970508395766434667098907546274134201801687403376149645366543459661729705294865130357867763372099312531468) (1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F00LogH1 = N3.frac (3939053380877327584309510025915588115244529792040909932186951456838712726981334340319681840011169) (11812684017181647396096652445423550745267764446231982390043155001405253137411711618694973370081155) := rfl
  have hInt19 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11812684017181647396096652445423550745267764446231982390043155001405253137411711618694973370081155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (200746595398004394561 : Int) * (3939053380877327584309510025915588115244529792040909932186951456838712726981334340319681840011169 : Int) * (1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 : Int) = (263583851767374060416416821341895764218966671876138981312193667498086741789352093101519534710810080215115594440950603 : Int) * 318010639879598413597249 * 11812684017181647396096652445423550745267764446231982390043155001405253137411711618694973370081155 := rfl
  have hBridge23 : ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH1) = N3.frac (263583851767374060416416821341895764218966671876138981312193667498086741789352093101519534710810080215115594440950603) (1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 + (263583851767374060416416821341895764218966671876138981312193667498086741789352093101519534710810080215115594440950603 : Int) * 1) * (1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 : Int) = (1252449984851580970508395766434667098907546274134201801687403376149645366543459661729705294865130357867763372099312531468 : Int) * 1 * 1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH1)) = N3.frac (1252449984851580970508395766434667098907546274134201801687403376149645366543459661729705294865130357867763372099312531468) (1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1252449984851580970508395766434667098907546274134201801687403376149645366543459661729705294865130357867763372099312531468 : Int) * 1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 = (1252449984851580970508395766434667098907546274134201801687403376149645366543459661729705294865130357867763372099312531468 : Int) * 1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082F00LogY ^ 2) * q11EdgeS001G038082F00LogH1)) = q11EdgeS001G038082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F00LogY ^ 2) 0 5 q11EdgeS001G038082F00LogH1 q11EdgeS001G038082F00LogH0 q11EdgeS001G038082F00LogH1_exact hBridge32
theorem q11EdgeS001G038082F00LogP0_exact : (q11EdgeS001G038082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082F00LogP0 := by
  have hBridge1 : q11EdgeS001G038082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082F00LogP1_exact : (q11EdgeS001G038082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082F00LogP1 := by
  have hBridge1 : q11EdgeS001G038082F00LogP1 = N3.frac (200746595398004394561) (318010639879598413597249) := rfl
  have hBridge2 : q11EdgeS001G038082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt4 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge8 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge10 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (200746595398004394561 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 1 * 318010639879598413597249 := rfl
  have hBridge15 : (q11EdgeS001G038082F00LogP0 * (q11EdgeS001G038082F00LogY ^ 2)) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200746595398004394561 : Int) * 318010639879598413597249 = (200746595398004394561 : Int) * 318010639879598413597249 := rfl
  have hBridge19 : (q11EdgeS001G038082F00LogP0 * (q11EdgeS001G038082F00LogY ^ 2)) = q11EdgeS001G038082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F00LogY ^ 2) 0 q11EdgeS001G038082F00LogP0 q11EdgeS001G038082F00LogP1 q11EdgeS001G038082F00LogP0_exact hBridge19
theorem q11EdgeS001G038082F00LogP2_exact : (q11EdgeS001G038082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082F00LogP2 := by
  have hBridge1 : q11EdgeS001G038082F00LogP2 = N3.frac (40299195563890079164722037679868166382721) (101130767076631628916588255467019114488380368001) := rfl
  have hBridge2 : q11EdgeS001G038082F00LogP1 = N3.frac (200746595398004394561) (318010639879598413597249) := rfl
  have hBridge3 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt4 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge8 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge10 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge9.trans hBridge8
  have hInt11 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101130767076631628916588255467019114488380368001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200746595398004394561 : Int) * (200746595398004394561 : Int) * (101130767076631628916588255467019114488380368001 : Int) = (40299195563890079164722037679868166382721 : Int) * 318010639879598413597249 * 318010639879598413597249 := rfl
  have hBridge15 : (q11EdgeS001G038082F00LogP1 * (q11EdgeS001G038082F00LogY ^ 2)) = N3.frac (40299195563890079164722037679868166382721) (101130767076631628916588255467019114488380368001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101130767076631628916588255467019114488380368001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101130767076631628916588255467019114488380368001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40299195563890079164722037679868166382721 : Int) * 101130767076631628916588255467019114488380368001 = (40299195563890079164722037679868166382721 : Int) * 101130767076631628916588255467019114488380368001 := rfl
  have hBridge19 : (q11EdgeS001G038082F00LogP1 * (q11EdgeS001G038082F00LogY ^ 2)) = q11EdgeS001G038082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F00LogY ^ 2) 1 q11EdgeS001G038082F00LogP1 q11EdgeS001G038082F00LogP2 q11EdgeS001G038082F00LogP1_exact hBridge19
theorem q11EdgeS001G038082F00LogP3_exact : (q11EdgeS001G038082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082F00LogP3 := by
  have hBridge1 : q11EdgeS001G038082F00LogP3 = N3.frac (8089926306729295278299801137604789646854866284447085016780481) (32160659949554248565853188507349094645696004837119540382106268821229249) := rfl
  have hBridge2 : q11EdgeS001G038082F00LogP2 = N3.frac (40299195563890079164722037679868166382721) (101130767076631628916588255467019114488380368001) := rfl
  have hBridge3 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt4 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge8 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge10 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge9.trans hBridge8
  have hInt11 : (101130767076631628916588255467019114488380368001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32160659949554248565853188507349094645696004837119540382106268821229249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40299195563890079164722037679868166382721 : Int) * (200746595398004394561 : Int) * (32160659949554248565853188507349094645696004837119540382106268821229249 : Int) = (8089926306729295278299801137604789646854866284447085016780481 : Int) * 101130767076631628916588255467019114488380368001 * 318010639879598413597249 := rfl
  have hBridge15 : (q11EdgeS001G038082F00LogP2 * (q11EdgeS001G038082F00LogY ^ 2)) = N3.frac (8089926306729295278299801137604789646854866284447085016780481) (32160659949554248565853188507349094645696004837119540382106268821229249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32160659949554248565853188507349094645696004837119540382106268821229249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32160659949554248565853188507349094645696004837119540382106268821229249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8089926306729295278299801137604789646854866284447085016780481 : Int) * 32160659949554248565853188507349094645696004837119540382106268821229249 = (8089926306729295278299801137604789646854866284447085016780481 : Int) * 32160659949554248565853188507349094645696004837119540382106268821229249 := rfl
  have hBridge19 : (q11EdgeS001G038082F00LogP2 * (q11EdgeS001G038082F00LogY ^ 2)) = q11EdgeS001G038082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F00LogY ^ 2) 2 q11EdgeS001G038082F00LogP2 q11EdgeS001G038082F00LogP3 q11EdgeS001G038082F00LogP2_exact hBridge19
theorem q11EdgeS001G038082F00LogP4_exact : (q11EdgeS001G038082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082F00LogP4 := by
  have hBridge1 : q11EdgeS001G038082F00LogP4 = N3.frac (1624025163096657835621162414913196330516460218873285828172173105957204865847363841) (10227432049507919823460305147552857788110618568166218519517883118099786266157326076792184736001) := rfl
  have hBridge2 : q11EdgeS001G038082F00LogP3 = N3.frac (8089926306729295278299801137604789646854866284447085016780481) (32160659949554248565853188507349094645696004837119540382106268821229249) := rfl
  have hBridge3 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt4 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge8 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge10 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge9.trans hBridge8
  have hInt11 : (32160659949554248565853188507349094645696004837119540382106268821229249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10227432049507919823460305147552857788110618568166218519517883118099786266157326076792184736001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8089926306729295278299801137604789646854866284447085016780481 : Int) * (200746595398004394561 : Int) * (10227432049507919823460305147552857788110618568166218519517883118099786266157326076792184736001 : Int) = (1624025163096657835621162414913196330516460218873285828172173105957204865847363841 : Int) * 32160659949554248565853188507349094645696004837119540382106268821229249 * 318010639879598413597249 := rfl
  have hBridge15 : (q11EdgeS001G038082F00LogP3 * (q11EdgeS001G038082F00LogY ^ 2)) = N3.frac (1624025163096657835621162414913196330516460218873285828172173105957204865847363841) (10227432049507919823460305147552857788110618568166218519517883118099786266157326076792184736001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10227432049507919823460305147552857788110618568166218519517883118099786266157326076792184736001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10227432049507919823460305147552857788110618568166218519517883118099786266157326076792184736001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1624025163096657835621162414913196330516460218873285828172173105957204865847363841 : Int) * 10227432049507919823460305147552857788110618568166218519517883118099786266157326076792184736001 = (1624025163096657835621162414913196330516460218873285828172173105957204865847363841 : Int) * 10227432049507919823460305147552857788110618568166218519517883118099786266157326076792184736001 := rfl
  have hBridge19 : (q11EdgeS001G038082F00LogP3 * (q11EdgeS001G038082F00LogY ^ 2)) = q11EdgeS001G038082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F00LogY ^ 2) 3 q11EdgeS001G038082F00LogP3 q11EdgeS001G038082F00LogP4 q11EdgeS001G038082F00LogP3_exact hBridge19
theorem q11EdgeS001G038082F00LogP5_exact : (q11EdgeS001G038082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082F00LogP5 := by
  have hBridge1 : q11EdgeS001G038082F00LogP5 = N3.frac (326017522332342868171132646524778790224249363288297464324822496389850326840474305814294666775088468801) (3252432210389126224540206102891753774398252746655391331704132941512070856627715089965204611247842981266359107804861249) := rfl
  have hBridge2 : q11EdgeS001G038082F00LogP4 = N3.frac (1624025163096657835621162414913196330516460218873285828172173105957204865847363841) (10227432049507919823460305147552857788110618568166218519517883118099786266157326076792184736001) := rfl
  have hBridge3 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt4 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge8 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge10 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge9.trans hBridge8
  have hInt11 : (10227432049507919823460305147552857788110618568166218519517883118099786266157326076792184736001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3252432210389126224540206102891753774398252746655391331704132941512070856627715089965204611247842981266359107804861249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1624025163096657835621162414913196330516460218873285828172173105957204865847363841 : Int) * (200746595398004394561 : Int) * (3252432210389126224540206102891753774398252746655391331704132941512070856627715089965204611247842981266359107804861249 : Int) = (326017522332342868171132646524778790224249363288297464324822496389850326840474305814294666775088468801 : Int) * 10227432049507919823460305147552857788110618568166218519517883118099786266157326076792184736001 * 318010639879598413597249 := rfl
  have hBridge15 : (q11EdgeS001G038082F00LogP4 * (q11EdgeS001G038082F00LogY ^ 2)) = N3.frac (326017522332342868171132646524778790224249363288297464324822496389850326840474305814294666775088468801) (3252432210389126224540206102891753774398252746655391331704132941512070856627715089965204611247842981266359107804861249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3252432210389126224540206102891753774398252746655391331704132941512070856627715089965204611247842981266359107804861249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3252432210389126224540206102891753774398252746655391331704132941512070856627715089965204611247842981266359107804861249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (326017522332342868171132646524778790224249363288297464324822496389850326840474305814294666775088468801 : Int) * 3252432210389126224540206102891753774398252746655391331704132941512070856627715089965204611247842981266359107804861249 = (326017522332342868171132646524778790224249363288297464324822496389850326840474305814294666775088468801 : Int) * 3252432210389126224540206102891753774398252746655391331704132941512070856627715089965204611247842981266359107804861249 := rfl
  have hBridge19 : (q11EdgeS001G038082F00LogP4 * (q11EdgeS001G038082F00LogY ^ 2)) = q11EdgeS001G038082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F00LogY ^ 2) 4 q11EdgeS001G038082F00LogP4 q11EdgeS001G038082F00LogP5 q11EdgeS001G038082F00LogP4_exact hBridge19
theorem q11EdgeS001G038082F00LogP6_exact : (q11EdgeS001G038082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082F00LogP6 := by
  have hBridge1 : q11EdgeS001G038082F00LogP6 = N3.frac (65446907648310695750050175958305811583453549198700112566590662514734719992297312636759300797453751884634810977354542591361) (1034308048390862681908557848757248556903965081940846306126847603619301017693458101888208738188265544884693013934734987332431690082943413104001) := rfl
  have hBridge2 : q11EdgeS001G038082F00LogP5 = N3.frac (326017522332342868171132646524778790224249363288297464324822496389850326840474305814294666775088468801) (3252432210389126224540206102891753774398252746655391331704132941512070856627715089965204611247842981266359107804861249) := rfl
  have hBridge3 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hInt4 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge8 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge10 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge9.trans hBridge8
  have hInt11 : (3252432210389126224540206102891753774398252746655391331704132941512070856627715089965204611247842981266359107804861249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1034308048390862681908557848757248556903965081940846306126847603619301017693458101888208738188265544884693013934734987332431690082943413104001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (326017522332342868171132646524778790224249363288297464324822496389850326840474305814294666775088468801 : Int) * (200746595398004394561 : Int) * (1034308048390862681908557848757248556903965081940846306126847603619301017693458101888208738188265544884693013934734987332431690082943413104001 : Int) = (65446907648310695750050175958305811583453549198700112566590662514734719992297312636759300797453751884634810977354542591361 : Int) * 3252432210389126224540206102891753774398252746655391331704132941512070856627715089965204611247842981266359107804861249 * 318010639879598413597249 := rfl
  have hBridge15 : (q11EdgeS001G038082F00LogP5 * (q11EdgeS001G038082F00LogY ^ 2)) = N3.frac (65446907648310695750050175958305811583453549198700112566590662514734719992297312636759300797453751884634810977354542591361) (1034308048390862681908557848757248556903965081940846306126847603619301017693458101888208738188265544884693013934734987332431690082943413104001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1034308048390862681908557848757248556903965081940846306126847603619301017693458101888208738188265544884693013934734987332431690082943413104001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1034308048390862681908557848757248556903965081940846306126847603619301017693458101888208738188265544884693013934734987332431690082943413104001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65446907648310695750050175958305811583453549198700112566590662514734719992297312636759300797453751884634810977354542591361 : Int) * 1034308048390862681908557848757248556903965081940846306126847603619301017693458101888208738188265544884693013934734987332431690082943413104001 = (65446907648310695750050175958305811583453549198700112566590662514734719992297312636759300797453751884634810977354542591361 : Int) * 1034308048390862681908557848757248556903965081940846306126847603619301017693458101888208738188265544884693013934734987332431690082943413104001 := rfl
  have hBridge19 : (q11EdgeS001G038082F00LogP5 * (q11EdgeS001G038082F00LogY ^ 2)) = q11EdgeS001G038082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F00LogY ^ 2) 5 q11EdgeS001G038082F00LogP5 q11EdgeS001G038082F00LogP6 q11EdgeS001G038082F00LogP5_exact hBridge19
def q11EdgeS001G038082F00LogPositive : QI := ⟨((2341631887333 : Rat) / 1099511627776), ((2341631887335 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082F00LogPositive_exact : logPos q11EdgeS001G038082F00LogArgument q11EdgeS001G038082F00LogK = q11EdgeS001G038082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082F00LogArgument q11EdgeS001G038082F00LogK q11EdgeS001G038082F00LogDown q11EdgeS001G038082F00LogUp q11EdgeS001G038082F00LogY q11EdgeS001G038082F00LogH0 q11EdgeS001G038082F00LogP6 q11EdgeS001G038082F00LogPositive
    q11EdgeS001G038082F00LogDown_exact q11EdgeS001G038082F00LogUp_exact q11EdgeS001G038082F00LogY_exact q11EdgeS001G038082F00LogH0_exact q11EdgeS001G038082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F00LogDown = N3.frac (289046414113) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G038082F00LogUp = N3.frac (1156185656453) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082F00LogY = N3.frac (14168507169) (563924321057) := rfl
  have hBridge7 : q11EdgeS001G038082F00LogH0 = N3.frac (1252449984851580970508395766434667098907546274134201801687403376149645366543459661729705294865130357867763372099312531468) (1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865) := rfl
  have hBridge8 : q11EdgeS001G038082F00LogP6 = N3.frac (65446907648310695750050175958305811583453549198700112566590662514734719992297312636759300797453751884634810977354542591361) (1034308048390862681908557848757248556903965081940846306126847603619301017693458101888208738188265544884693013934734987332431690082943413104001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (289046414113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289046414112 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (563924321057 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563924321056 rfl
  have hInt15 : (0 : Int) * 563924321057 ≤ (14168507169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14168507169 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G038082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14168507169 : Int) * (1252449984851580970508395766434667098907546274134201801687403376149645366543459661729705294865130357867763372099312531468 : Int) * (706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305 : Int) = (17745346589183566381632182991418830361000001453269677495300691031971053992678640967279644410553858363568940891584724182075896094092 : Int) * 563924321057 * 1252186400999813596447979349613325203143327307462325662706091182482147279801670309636603775330419547787548256504871580865 := rfl
  have hBridge21 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogH0) = N3.frac (17745346589183566381632182991418830361000001453269677495300691031971053992678640967279644410553858363568940891584724182075896094092) (706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (17745346589183566381632182991418830361000001453269677495300691031971053992678640967279644410553858363568940891584724182075896094092 : Int) * (706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305 : Int) = (35490693178367132763264365982837660722000002906539354990601382063942107985357281934559288821107716727137881783169448364151792188184 : Int) * 1 * 706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogH0)) = N3.frac (35490693178367132763264365982837660722000002906539354990601382063942107985357281934559288821107716727137881783169448364151792188184) (706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1034308048390862681908557848757248556903965081940846306126847603619301017693458101888208738188265544884693013934734987332431690082943413104001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (583271463952607939257801641818439883659461538784727125018568914190721782303692504257784042396712315643526667235016467840665036386854904250824040855249057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14168507169 : Int) * (65446907648310695750050175958305811583453549198700112566590662514734719992297312636759300797453751884634810977354542591361 : Int) * (583271463952607939257801641818439883659461538784727125018568914190721782303692504257784042396712315643526667235016467840665036386854904250824040855249057 : Int) = (927284980203971023473963750174967336514524853600276750380846791728478448344072098873358446276150900523395580279607733360414165967009 : Int) * 563924321057 * 1034308048390862681908557848757248556903965081940846306126847603619301017693458101888208738188265544884693013934734987332431690082943413104001 := rfl
  have hBridge31 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogP6) = N3.frac (927284980203971023473963750174967336514524853600276750380846791728478448344072098873358446276150900523395580279607733360414165967009) (583271463952607939257801641818439883659461538784727125018568914190721782303692504257784042396712315643526667235016467840665036386854904250824040855249057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (563924321057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14168507169 : Int) * (14168507169 : Int) * (318010639879598413597249 : Int) = (200746595398004394561 : Int) * 563924321057 * 563924321057 := rfl
  have hBridge36 : (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) = N3.frac (200746595398004394561) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G038082F00LogY ^ 2) = (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogY) := pow_two q11EdgeS001G038082F00LogY
  have hBridge38 : (q11EdgeS001G038082F00LogY ^ 2) = N3.frac (200746595398004394561) (318010639879598413597249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 318010639879598413597249 - (200746595398004394561 : Int) * 1) * (318010639879598413597249 : Int) = (317809893284200409202688 : Int) * 1 * 318010639879598413597249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G038082F00LogY ^ 2)) = N3.frac (317809893284200409202688) (318010639879598413597249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (583271463952607939257801641818439883659461538784727125018568914190721782303692504257784042396712315643526667235016467840665036386854904250824040855249057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (318010639879598413597249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (582903269477650663960532593566925100750160371359960020633972388456775911871739463049992272822495198873511606078426705987538333053505937826287143861878784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (317809893284200409202688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (927284980203971023473963750174967336514524853600276750380846791728478448344072098873358446276150900523395580279607733360414165967009 : Int) * 318010639879598413597249 * (582903269477650663960532593566925100750160371359960020633972388456775911871739463049992272822495198873511606078426705987538333053505937826287143861878784 : Int) = (927284980203971023473963750174967336514524853600276750380846791728478448344072098873358446276150900523395580279607733360414165967009 : Int) * 583271463952607939257801641818439883659461538784727125018568914190721782303692504257784042396712315643526667235016467840665036386854904250824040855249057 * (317809893284200409202688 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogP6) / ((1 : Rat) - (q11EdgeS001G038082F00LogY ^ 2))) = N3.frac (927284980203971023473963750174967336514524853600276750380846791728478448344072098873358446276150900523395580279607733360414165967009) (582903269477650663960532593566925100750160371359960020633972388456775911871739463049992272822495198873511606078426705987538333053505937826287143861878784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (582903269477650663960532593566925100750160371359960020633972388456775911871739463049992272822495198873511606078426705987538333053505937826287143861878784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (291451634738825331980266296783462550375080185679980010316986194228387955935869731524996136411247599436755803039213352993769166526752968913143571930939392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (927284980203971023473963750174967336514524853600276750380846791728478448344072098873358446276150900523395580279607733360414165967009 : Int) * (291451634738825331980266296783462550375080185679980010316986194228387955935869731524996136411247599436755803039213352993769166526752968913143571930939392 : Int) = (927284980203971023473963750174967336514524853600276750380846791728478448344072098873358446276150900523395580279607733360414165967009 : Int) * 1 * 582903269477650663960532593566925100750160371359960020633972388456775911871739463049992272822495198873511606078426705987538333053505937826287143861878784 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogP6) / ((1 : Rat) - (q11EdgeS001G038082F00LogY ^ 2)))) = N3.frac (927284980203971023473963750174967336514524853600276750380846791728478448344072098873358446276150900523395580279607733360414165967009) (291451634738825331980266296783462550375080185679980010316986194228387955935869731524996136411247599436755803039213352993769166526752968913143571930939392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G038082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G038082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G038082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G038082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1156185656453 : Int) * 274877906944 - (289046414113 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G038082F00LogUp - q11EdgeS001G038082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1156185656452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (289046414113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1156185656452 : Int) = (1 : Int) * 1099511627776 * (289046414113 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G038082F00LogUp - q11EdgeS001G038082F00LogDown) / q11EdgeS001G038082F00LogDown) = N3.frac (1) (1156185656452) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (291451634738825331980266296783462550375080185679980010316986194228387955935869731524996136411247599436755803039213352993769166526752968913143571930939392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((35490693178367132763264365982837660722000002906539354990601382063942107985357281934559288821107716727137881783169448364151792188184 : Int) * 291451634738825331980266296783462550375080185679980010316986194228387955935869731524996136411247599436755803039213352993769166526752968913143571930939392 - (927284980203971023473963750174967336514524853600276750380846791728478448344072098873358446276150900523395580279607733360414165967009 : Int) * 706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305) * (112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920 : Int) = (5639646705799578950837409875687664747661424776108636230598133577083550061050107739149597848716780978426704230802251841118810519266532188811288657250020831 : Int) * 706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305 * 291451634738825331980266296783462550375080185679980010316986194228387955935869731524996136411247599436755803039213352993769166526752968913143571930939392 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogP6) / ((1 : Rat) - (q11EdgeS001G038082F00LogY ^ 2))))) = N3.frac (5639646705799578950837409875687664747661424776108636230598133577083550061050107739149597848716780978426704230802251841118810519266532188811288657250020831) (112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G038082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10701072633213782578697445322192485989990794323615293881610840299408851913004860557281829120476753786387537400254930582294571791915883353382136840192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5639646705799578950837409875687664747661424776108636230598133577083550061050107739149597848716780978426704230802251841118810519266532188811288657250020831 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920) * (10701072633213782578697445322192485989990794323615293881610840299408851913004860557281829120476753786387537400254930582294571791915883353382136840192000000000000000000000 : Int) = (22790093595730586791093728550177432411728557975283174815704804998600938889613751979784242535125322176114171435410246324375155450085457150439754896597512682345582120923567 : Int) * 112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogP6) / ((1 : Rat) - (q11EdgeS001G038082F00LogY ^ 2))))) + ((q11EdgeS001G038082F00LogK : Rat) * L2.lo)) = N3.frac (22790093595730586791093728550177432411728557975283174815704804998600938889613751979784242535125322176114171435410246324375155450085457150439754896597512682345582120923567) (10701072633213782578697445322192485989990794323615293881610840299408851913004860557281829120476753786387537400254930582294571791915883353382136840192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (291451634738825331980266296783462550375080185679980010316986194228387955935869731524996136411247599436755803039213352993769166526752968913143571930939392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((35490693178367132763264365982837660722000002906539354990601382063942107985357281934559288821107716727137881783169448364151792188184 : Int) * 291451634738825331980266296783462550375080185679980010316986194228387955935869731524996136411247599436755803039213352993769166526752968913143571930939392 + (927284980203971023473963750174967336514524853600276750380846791728478448344072098873358446276150900523395580279607733360414165967009 : Int) * 706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305) * (112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920 : Int) = (5639646705799578951551419310444722435736376863743361079714317714355763158843359768780526253941716494559190234434888034521825116081830143498807565044617761 : Int) * 706138366020628228360484141550250850662747454120619888947760055419579196785636338976376748398529809325054117028133790052269397774305 * 291451634738825331980266296783462550375080185679980010316986194228387955935869731524996136411247599436755803039213352993769166526752968913143571930939392 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogP6) / ((1 : Rat) - (q11EdgeS001G038082F00LogY ^ 2))))) = N3.frac (5639646705799578951551419310444722435736376863743361079714317714355763158843359768780526253941716494559190234434888034521825116081830143498807565044617761) (112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1156185656452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5639646705799578951551419310444722435736376863743361079714317714355763158843359768780526253941716494559190234434888034521825116081830143498807565044617761 : Int) * 1156185656452 + (1 : Int) * 112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920) * (112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920 : Int) = (5639646705896629869583722539314568806510295652357526847424888045948652160138791455445366458692203158589478423411919179035936838967815013707519730296754721 : Int) * 112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920 * 1156185656452 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogP6) / ((1 : Rat) - (q11EdgeS001G038082F00LogY ^ 2))))) + ((q11EdgeS001G038082F00LogUp - q11EdgeS001G038082F00LogDown) / q11EdgeS001G038082F00LogDown)) = N3.frac (5639646705896629869583722539314568806510295652357526847424888045948652160138791455445366458692203158589478423411919179035936838967815013707519730296754721) (112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G038082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10701072633213782578697445322192485989990794323615293881610840299408851913004860557281829120476753786387537400254930582294571791915883353382136840192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5639646705896629869583722539314568806510295652357526847424888045948652160138791455445366458692203158589478423411919179035936838967815013707519730296754721 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920) * (10701072633213782578697445322192485989990794323615293881610840299408851913004860557281829120476753786387537400254930582294571791915883353382136840192000000000000000000000 : Int) = (22790093595739842287985030592351795292176525356668385793498495878739858625618085740105817385120110510014064693520736962656651428651777021160049320691248717606229019725393 : Int) * 112208879374447752812402524261633081894405871486792303972039684777929363035309846637123512518330325783150984170097140902601129112799893031560275193411665920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogP6) / ((1 : Rat) - (q11EdgeS001G038082F00LogY ^ 2))))) + ((q11EdgeS001G038082F00LogUp - q11EdgeS001G038082F00LogDown) / q11EdgeS001G038082F00LogDown)) + ((q11EdgeS001G038082F00LogK : Rat) * L2.hi)) = N3.frac (22790093595739842287985030592351795292176525356668385793498495878739858625618085740105817385120110510014064693520736962656651428651777021160049320691248717606229019725393) (10701072633213782578697445322192485989990794323615293881610840299408851913004860557281829120476753786387537400254930582294571791915883353382136840192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10701072633213782578697445322192485989990794323615293881610840299408851913004860557281829120476753786387537400254930582294571791915883353382136840192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2341631887333 : Int) * 10701072633213782578697445322192485989990794323615293881610840299408851913004860557281829120476753786387537400254930582294571791915883353382136840192000000000000000000000 ≤ (22790093595730586791093728550177432411728557975283174815704804998600938889613751979784242535125322176114171435410246324375155450085457150439754896597512682345582120923567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9224605603895446999509966386583553965686532340919520179575011904839265256975475302439436443920054660365047705509256151445221025023342713135763190659015538953620650196992 rfl
  have hInt114 : (22790093595730586791093728550177432411728557975283174815704804998600938889613751979784242535125322176114171435410246324375155450085457150439754896597512682345582120923567 : Int) * 1099511627776 < ((2341631887333 : Int)+1) * 10701072633213782578697445322192485989990794323615293881610840299408851913004860557281829120476753786387537400254930582294571791915883353382136840192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1476467029318335579187478935608932024304261982695773702035828394569586656029385254842392676556699126022489694745674430849350766892540640246373649532984461046379349803007 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogP6) / ((1 : Rat) - (q11EdgeS001G038082F00LogY ^ 2))))) + ((q11EdgeS001G038082F00LogK : Rat) * L2.lo))) = N3.frac (2341631887333) 1099511627776 := root129_rdn_cert (2341631887333 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10701072633213782578697445322192485989990794323615293881610840299408851913004860557281829120476753786387537400254930582294571791915883353382136840192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2341631887335 : Int)-1) * 10701072633213782578697445322192485989990794323615293881610840299408851913004860557281829120476753786387537400254930582294571791915883353382136840192000000000000000000000 < (22790093595739842287985030592351795292176525356668385793498495878739858625618085740105817385120110510014064693520736962656651428651777021160049320691248717606229019725393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8700059423512880548019254161447767553101261904429875022473919549767620345536419274750353446289939331691186064151188263003017058672263193033808085169419675315669951315967 rfl
  have hInt118 : (22790093595739842287985030592351795292176525356668385793498495878739858625618085740105817385120110510014064693520736962656651428651777021160049320691248717606229019725393 : Int) * 1099511627776 ≤ (2341631887335 : Int) * 10701072633213782578697445322192485989990794323615293881610840299408851913004860557281829120476753786387537400254930582294571791915883353382136840192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2001013209700902030678191160744718436889532419185418859136920749641231567468441282531475674186814454696351336103742319291554733243620160348328755022580324684330048684032 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogP6) / ((1 : Rat) - (q11EdgeS001G038082F00LogY ^ 2))))) + ((q11EdgeS001G038082F00LogUp - q11EdgeS001G038082F00LogDown) / q11EdgeS001G038082F00LogDown)) + ((q11EdgeS001G038082F00LogK : Rat) * L2.hi))) = N3.frac (2341631887335) 1099511627776 := root129_rup_cert (2341631887335 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G038082F00LogPositive.lo = N3.frac (2341631887333) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G038082F00LogPositive.hi = N3.frac (2341631887335) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2341631887333 : Int) * 1099511627776 = (2341631887333 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogP6) / ((1 : Rat) - (q11EdgeS001G038082F00LogY ^ 2))))) + ((q11EdgeS001G038082F00LogK : Rat) * L2.lo))) = q11EdgeS001G038082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2341631887335 : Int) * 1099511627776 = (2341631887335 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082F00LogY * q11EdgeS001G038082F00LogP6) / ((1 : Rat) - (q11EdgeS001G038082F00LogY ^ 2))))) + ((q11EdgeS001G038082F00LogUp - q11EdgeS001G038082F00LogDown) / q11EdgeS001G038082F00LogDown)) + ((q11EdgeS001G038082F00LogK : Rat) * L2.hi))) = q11EdgeS001G038082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G038082F00LogValue : QI := ⟨((2341631887333 : Rat) / 1099511627776), ((2341631887335 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082F00LogValue_exact : logI q11EdgeS001G038082F00LogArgument = q11EdgeS001G038082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082F00LogArgument q11EdgeS001G038082F00LogK q11EdgeS001G038082F00LogPositive q11EdgeS001G038082F00LogValue q11EdgeS001G038082F00LogK_exact q11EdgeS001G038082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F00LogArgument = N3.frac (13240012155304191464339056831465262795145481) (1573876482921484851173882678244162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt7 : (0 : Int) * 1573876482921484851173882678244162025000000 < (13240012155304191464339056831465262795145481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13240012155304191464339056831465262795145480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082F00LogPositive.lo = N3.frac (2341631887333) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G038082F00LogPositive.hi = N3.frac (2341631887335) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G038082F00LogValue.lo = N3.frac (2341631887333) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G038082F00LogValue.hi = N3.frac (2341631887335) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2341631887333 : Int) * 1099511627776 = (2341631887333 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G038082F00LogPositive.lo = q11EdgeS001G038082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2341631887335 : Int) * 1099511627776 = (2341631887335 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G038082F00LogPositive.hi = q11EdgeS001G038082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082F00AtanMagnitude : Rat := ((519226987220227561563 : Rat) / 24650871025000000000)
def q11EdgeS001G038082F00AtanReduced : Rat := ((24650871025000000000 : Rat) / 519226987220227561563)
def q11EdgeS001G038082F00AtanRatio : Rat := ((24650871025000000000 : Rat) / 519226987220227561563)
def q11EdgeS001G038082F00AtanDown : Rat := ((52200521147 : Rat) / 1099511627776)
def q11EdgeS001G038082F00AtanUp : Rat := ((13050130287 : Rat) / 274877906944)
def q11EdgeS001G038082F00AtanIndex : Nat := 0
theorem q11EdgeS001G038082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082F00AtanArgument = q11EdgeS001G038082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082F00AtanArgument = N3.frac (519226987220227561563) (24650871025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24650871025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24650871024999999999 rfl
  have hInt5 : (0 : Int) * 24650871025000000000 ≤ (519226987220227561563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519226987220227561563 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082F00AtanMagnitude = N3.frac (519226987220227561563) (24650871025000000000) := rfl
  have hInt8 : (24650871025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24650871025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (519226987220227561563 : Int) * 24650871025000000000 = (519226987220227561563 : Int) * 24650871025000000000 := rfl
  have hBridge11 : q11EdgeS001G038082F00AtanArgument = q11EdgeS001G038082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082F00AtanMagnitude = q11EdgeS001G038082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G038082F00AtanMagnitude = N3.frac (519226987220227561563) (24650871025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24650871025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24650871024999999999 rfl
  have hInt5 : (1 : Int) * 24650871025000000000 < (519226987220227561563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494576116195227561562 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24650871025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (519226987220227561563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (519226987220227561563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24650871025000000000 * (519226987220227561563 : Int) = (24650871025000000000 : Int) * 1 * (519226987220227561563 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082F00AtanMagnitude) = N3.frac (24650871025000000000) (519226987220227561563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082F00AtanReduced = N3.frac (24650871025000000000) (519226987220227561563) := rfl
  have hInt14 : (519226987220227561563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (519226987220227561563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24650871025000000000 : Int) * 519226987220227561563 = (24650871025000000000 : Int) * 519226987220227561563 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082F00AtanMagnitude) = q11EdgeS001G038082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082F00AtanIndex_exact : atIdx q11EdgeS001G038082F00AtanReduced = q11EdgeS001G038082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G038082F00AtanReduced = N3.frac (24650871025000000000) (519226987220227561563) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (519226987220227561563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519226987220227561562 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24650871025000000000 : Int) * 8 < (1 : Int) * 519226987220227561563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322020019020227561562 rfl
  have hBridge13 : q11EdgeS001G038082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082F00AtanIndex]
theorem q11EdgeS001G038082F00AtanRatio_exact : (q11EdgeS001G038082F00AtanReduced - (q11EdgeS001G038082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082F00AtanReduced * ((q11EdgeS001G038082F00AtanIndex : Rat) / 4)) = q11EdgeS001G038082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G038082F00AtanReduced = N3.frac (24650871025000000000) (519226987220227561563) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (519226987220227561563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (519226987220227561563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24650871025000000000 : Int) * 1 - (0 : Int) * 519226987220227561563) * (519226987220227561563 : Int) = (24650871025000000000 : Int) * 519226987220227561563 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082F00AtanReduced - ((q11EdgeS001G038082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (24650871025000000000) (519226987220227561563) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (519226987220227561563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24650871025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 519226987220227561563 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082F00AtanReduced * ((q11EdgeS001G038082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082F00AtanReduced * ((q11EdgeS001G038082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (519226987220227561563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519226987220227561563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24650871025000000000 : Int) * 1 * (519226987220227561563 : Int) = (24650871025000000000 : Int) * 519226987220227561563 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082F00AtanReduced - ((q11EdgeS001G038082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082F00AtanReduced * ((q11EdgeS001G038082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24650871025000000000) (519226987220227561563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082F00AtanRatio = N3.frac (24650871025000000000) (519226987220227561563) := rfl
  have hInt35 : (519226987220227561563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (519226987220227561563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24650871025000000000 : Int) * 519226987220227561563 = (24650871025000000000 : Int) * 519226987220227561563 := rfl
  have hBridge38 : ((q11EdgeS001G038082F00AtanReduced - ((q11EdgeS001G038082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082F00AtanReduced * ((q11EdgeS001G038082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082F00AtanDown_exact : rdn q11EdgeS001G038082F00AtanRatio = q11EdgeS001G038082F00AtanDown := by
  have hBridge1 : q11EdgeS001G038082F00AtanRatio = N3.frac (24650871025000000000) (519226987220227561563) := rfl
  have hInt2 : 0 < (519226987220227561563 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52200521147 : Int) * 519226987220227561563 ≤ (24650871025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311396016878374127239 rfl
  have hInt4 : (24650871025000000000 : Int) * 1099511627776 < ((52200521147 : Int)+1) * 519226987220227561563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207830970341853434323 rfl
  have hBridge5 : (rdn q11EdgeS001G038082F00AtanRatio) = N3.frac (52200521147) 1099511627776 := root129_rdn_cert (52200521147 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52200521147 : Int) * 1099511627776 = (52200521147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082F00AtanRatio) = q11EdgeS001G038082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082F00AtanUp_exact : rup q11EdgeS001G038082F00AtanRatio = q11EdgeS001G038082F00AtanUp := by
  have hBridge1 : q11EdgeS001G038082F00AtanRatio = N3.frac (24650871025000000000) (519226987220227561563) := rfl
  have hInt2 : 0 < (519226987220227561563 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52200521148 : Int)-1) * 519226987220227561563 < (24650871025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311396016878374127238 rfl
  have hInt4 : (24650871025000000000 : Int) * 1099511627776 ≤ (52200521148 : Int) * 519226987220227561563 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207830970341853434324 rfl
  have hBridge5 : (rup q11EdgeS001G038082F00AtanRatio) = N3.frac (52200521148) 1099511627776 := root129_rup_cert (52200521148 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082F00AtanUp = N3.frac (13050130287) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52200521148 : Int) * 274877906944 = (13050130287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082F00AtanRatio) = q11EdgeS001G038082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082F00AtanH0 : Rat := ((8940782412681199726630781880135692986361177173809999441728267570535470945475126385004035816601894120454862777755104883321373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G038082F00AtanH1 : Rat := ((2463733959812661527027039432208381627573585257529406590752071936056128231305210497167829071532095963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G038082F00AtanH2 : Rat := ((1222457158775574845360575940091283872075650592207627330167766702790588149613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G038082F00AtanH3 : Rat := ((144435476843050658760027563278042303564366861898959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G038082F00AtanH4 : Rat := ((13273659966088755374007455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G038082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082F00AtanP1 : Rat := ((2724894408018394195609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G038082F00AtanP2 : Rat := ((7425049534849914945509582855376102154880881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G038082F00AtanP3 : Rat := ((20232475956772112167845230830991729341897443323314293339208251529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G038082F00AtanP4 : Rat := ((55131360594974938296913482560289990593928882910172100358186245880696552199811299336161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G038082F00AtanP5 : Rat := ((150227136191692859296378875925825850146932796014364220543721061212665927005328811074654429380565797281117049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G038082F00AtanP6 : Rat := ((409353083341361595679123495434354788996378335873817155476129750256671104805635503308319658887805243963481854791845899361330837841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G038082F00AtanH6_exact : hsum (-q11EdgeS001G038082F00AtanDown ^ 2) 6 0 = q11EdgeS001G038082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge8 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (-2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082F00AtanH5_exact : hsum (-q11EdgeS001G038082F00AtanDown ^ 2) 5 1 = q11EdgeS001G038082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge8 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (-2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2724894408018394195609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH6)) = q11EdgeS001G038082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F00AtanDown ^ 2) 5 0 q11EdgeS001G038082F00AtanH6 q11EdgeS001G038082F00AtanH5 q11EdgeS001G038082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9bf791719551a8a3 : q11EdgeS001G038082F00AtanH4 = N3.frac (13273659966088755374007455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanH4_exact : hsum (-q11EdgeS001G038082F00AtanDown ^ 2) 4 2 = q11EdgeS001G038082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge8 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (-2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F00AtanH4 = N3.frac (13273659966088755374007455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9bf791719551a8a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2724894408018394195609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2724894408018394195609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH5) = N3.frac (-2724894408018394195609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2724894408018394195609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273659966088755374007455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH5)) = N3.frac (13273659966088755374007455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273659966088755374007455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273659966088755374007455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH5)) = q11EdgeS001G038082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F00AtanDown ^ 2) 4 1 q11EdgeS001G038082F00AtanH5 q11EdgeS001G038082F00AtanH4 q11EdgeS001G038082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a365843a5c363df6 : q11EdgeS001G038082F00AtanH3 = N3.frac (144435476843050658760027563278042303564366861898959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanH3_exact : hsum (-q11EdgeS001G038082F00AtanDown ^ 2) 3 3 = q11EdgeS001G038082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge8 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (-2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F00AtanH3 = N3.frac (144435476843050658760027563278042303564366861898959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a365843a5c363df6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F00AtanH4 = N3.frac (13273659966088755374007455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9bf791719551a8a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2724894408018394195609 : Int) * (13273659966088755374007455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-36169321815532877448176451552816483081494265095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH4) = N3.frac (-36169321815532877448176451552816483081494265095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-36169321815532877448176451552816483081494265095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144435476843050658760027563278042303564366861898959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH4)) = N3.frac (144435476843050658760027563278042303564366861898959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144435476843050658760027563278042303564366861898959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144435476843050658760027563278042303564366861898959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH4)) = q11EdgeS001G038082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F00AtanDown ^ 2) 3 2 q11EdgeS001G038082F00AtanH4 q11EdgeS001G038082F00AtanH3 q11EdgeS001G038082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d56e81393204c241 : q11EdgeS001G038082F00AtanH2 = N3.frac (1222457158775574845360575940091283872075650592207627330167766702790588149613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanH2_exact : hsum (-q11EdgeS001G038082F00AtanDown ^ 2) 2 4 = q11EdgeS001G038082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge8 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (-2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F00AtanH2 = N3.frac (1222457158775574845360575940091283872075650592207627330167766702790588149613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d56e81393204c241
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F00AtanH3 = N3.frac (144435476843050658760027563278042303564366861898959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a365843a5c363df6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2724894408018394195609 : Int) * (144435476843050658760027563278042303564366861898959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-393571423169099008129845584711731878559149665435321562101278941039471031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH3) = N3.frac (-393571423169099008129845584711731878559149665435321562101278941039471031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-393571423169099008129845584711731878559149665435321562101278941039471031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222457158775574845360575940091283872075650592207627330167766702790588149613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH3)) = N3.frac (1222457158775574845360575940091283872075650592207627330167766702790588149613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222457158775574845360575940091283872075650592207627330167766702790588149613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222457158775574845360575940091283872075650592207627330167766702790588149613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH3)) = q11EdgeS001G038082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F00AtanDown ^ 2) 2 3 q11EdgeS001G038082F00AtanH3 q11EdgeS001G038082F00AtanH2 q11EdgeS001G038082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_78af7dc751e80ed1 : q11EdgeS001G038082F00AtanH1 = N3.frac (2463733959812661527027039432208381627573585257529406590752071936056128231305210497167829071532095963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanH1_exact : hsum (-q11EdgeS001G038082F00AtanDown ^ 2) 1 5 = q11EdgeS001G038082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge8 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (-2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F00AtanH1 = N3.frac (2463733959812661527027039432208381627573585257529406590752071936056128231305210497167829071532095963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_78af7dc751e80ed1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F00AtanH2 = N3.frac (1222457158775574845360575940091283872075650592207627330167766702790588149613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d56e81393204c241
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2724894408018394195609 : Int) * (1222457158775574845360575940091283872075650592207627330167766702790588149613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3331066675989618139210638417451064792538465792527358536761120978535551971429338108692138879649317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH2) = N3.frac (-3331066675989618139210638417451064792538465792527358536761120978535551971429338108692138879649317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3331066675989618139210638417451064792538465792527358536761120978535551971429338108692138879649317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463733959812661527027039432208381627573585257529406590752071936056128231305210497167829071532095963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH2)) = N3.frac (2463733959812661527027039432208381627573585257529406590752071936056128231305210497167829071532095963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463733959812661527027039432208381627573585257529406590752071936056128231305210497167829071532095963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463733959812661527027039432208381627573585257529406590752071936056128231305210497167829071532095963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH2)) = q11EdgeS001G038082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F00AtanDown ^ 2) 1 4 q11EdgeS001G038082F00AtanH2 q11EdgeS001G038082F00AtanH1 q11EdgeS001G038082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_838d56e5d29a0ee1 : q11EdgeS001G038082F00AtanH0 = N3.frac (8940782412681199726630781880135692986361177173809999441728267570535470945475126385004035816601894120454862777755104883321373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanH0_exact : hsum (-q11EdgeS001G038082F00AtanDown ^ 2) 0 6 = q11EdgeS001G038082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge8 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (-2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F00AtanH0 = N3.frac (8940782412681199726630781880135692986361177173809999441728267570535470945475126385004035816601894120454862777755104883321373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_838d56e5d29a0ee1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F00AtanH1 = N3.frac (2463733959812661527027039432208381627573585257529406590752071936056128231305210497167829071532095963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_78af7dc751e80ed1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2724894408018394195609 : Int) * (2463733959812661527027039432208381627573585257529406590752071936056128231305210497167829071532095963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6713414889938536526978050854743158191253398343260030229967099877873064813228354387685332513783465470541713130465181226467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH1) = N3.frac (-6713414889938536526978050854743158191253398343260030229967099877873064813228354387685332513783465470541713130465181226467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6713414889938536526978050854743158191253398343260030229967099877873064813228354387685332513783465470541713130465181226467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940782412681199726630781880135692986361177173809999441728267570535470945475126385004035816601894120454862777755104883321373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH1)) = N3.frac (8940782412681199726630781880135692986361177173809999441728267570535470945475126385004035816601894120454862777755104883321373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940782412681199726630781880135692986361177173809999441728267570535470945475126385004035816601894120454862777755104883321373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940782412681199726630781880135692986361177173809999441728267570535470945475126385004035816601894120454862777755104883321373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082F00AtanDown ^ 2)) * q11EdgeS001G038082F00AtanH1)) = q11EdgeS001G038082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F00AtanDown ^ 2) 0 5 q11EdgeS001G038082F00AtanH1 q11EdgeS001G038082F00AtanH0 q11EdgeS001G038082F00AtanH1_exact hBridge33
theorem q11EdgeS001G038082F00AtanP0_exact : (q11EdgeS001G038082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G038082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_71c3a33a6b350e76 : q11EdgeS001G038082F00AtanP1 = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanP1_exact : (q11EdgeS001G038082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G038082F00AtanP1 = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_71c3a33a6b350e76
  have hBridge2 : q11EdgeS001G038082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge10 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2724894408018394195609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F00AtanP0 * (q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2724894408018394195609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2724894408018394195609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F00AtanP0 * (q11EdgeS001G038082F00AtanDown ^ 2)) = q11EdgeS001G038082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F00AtanDown ^ 2) 0 q11EdgeS001G038082F00AtanP0 q11EdgeS001G038082F00AtanP1 q11EdgeS001G038082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4d5ee6d7a54036e9 : q11EdgeS001G038082F00AtanP2 = N3.frac (7425049534849914945509582855376102154880881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanP2_exact : (q11EdgeS001G038082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G038082F00AtanP2 = N3.frac (7425049534849914945509582855376102154880881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d5ee6d7a54036e9
  have hBridge2 : q11EdgeS001G038082F00AtanP1 = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_71c3a33a6b350e76
  have hBridge3 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge10 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2724894408018394195609 : Int) * (2724894408018394195609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7425049534849914945509582855376102154880881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F00AtanP1 * (q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (7425049534849914945509582855376102154880881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7425049534849914945509582855376102154880881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7425049534849914945509582855376102154880881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F00AtanP1 * (q11EdgeS001G038082F00AtanDown ^ 2)) = q11EdgeS001G038082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F00AtanDown ^ 2) 1 q11EdgeS001G038082F00AtanP1 q11EdgeS001G038082F00AtanP2 q11EdgeS001G038082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_041bcff40965437a : q11EdgeS001G038082F00AtanP3 = N3.frac (20232475956772112167845230830991729341897443323314293339208251529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanP3_exact : (q11EdgeS001G038082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G038082F00AtanP3 = N3.frac (20232475956772112167845230830991729341897443323314293339208251529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_041bcff40965437a
  have hBridge2 : q11EdgeS001G038082F00AtanP2 = N3.frac (7425049534849914945509582855376102154880881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d5ee6d7a54036e9
  have hBridge3 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge10 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7425049534849914945509582855376102154880881 : Int) * (2724894408018394195609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (20232475956772112167845230830991729341897443323314293339208251529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F00AtanP2 * (q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (20232475956772112167845230830991729341897443323314293339208251529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20232475956772112167845230830991729341897443323314293339208251529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (20232475956772112167845230830991729341897443323314293339208251529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F00AtanP2 * (q11EdgeS001G038082F00AtanDown ^ 2)) = q11EdgeS001G038082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F00AtanDown ^ 2) 2 q11EdgeS001G038082F00AtanP2 q11EdgeS001G038082F00AtanP3 q11EdgeS001G038082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e0055fefb5577c0 : q11EdgeS001G038082F00AtanP4 = N3.frac (55131360594974938296913482560289990593928882910172100358186245880696552199811299336161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanP4_exact : (q11EdgeS001G038082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G038082F00AtanP4 = N3.frac (55131360594974938296913482560289990593928882910172100358186245880696552199811299336161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e0055fefb5577c0
  have hBridge2 : q11EdgeS001G038082F00AtanP3 = N3.frac (20232475956772112167845230830991729341897443323314293339208251529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_041bcff40965437a
  have hBridge3 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge10 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20232475956772112167845230830991729341897443323314293339208251529 : Int) * (2724894408018394195609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (55131360594974938296913482560289990593928882910172100358186245880696552199811299336161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F00AtanP3 * (q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (55131360594974938296913482560289990593928882910172100358186245880696552199811299336161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55131360594974938296913482560289990593928882910172100358186245880696552199811299336161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (55131360594974938296913482560289990593928882910172100358186245880696552199811299336161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F00AtanP3 * (q11EdgeS001G038082F00AtanDown ^ 2)) = q11EdgeS001G038082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F00AtanDown ^ 2) 3 q11EdgeS001G038082F00AtanP3 q11EdgeS001G038082F00AtanP4 q11EdgeS001G038082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b790e70ebdb52505 : q11EdgeS001G038082F00AtanP5 = N3.frac (150227136191692859296378875925825850146932796014364220543721061212665927005328811074654429380565797281117049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanP5_exact : (q11EdgeS001G038082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G038082F00AtanP5 = N3.frac (150227136191692859296378875925825850146932796014364220543721061212665927005328811074654429380565797281117049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b790e70ebdb52505
  have hBridge2 : q11EdgeS001G038082F00AtanP4 = N3.frac (55131360594974938296913482560289990593928882910172100358186245880696552199811299336161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e0055fefb5577c0
  have hBridge3 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge10 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55131360594974938296913482560289990593928882910172100358186245880696552199811299336161 : Int) * (2724894408018394195609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (150227136191692859296378875925825850146932796014364220543721061212665927005328811074654429380565797281117049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F00AtanP4 * (q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (150227136191692859296378875925825850146932796014364220543721061212665927005328811074654429380565797281117049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150227136191692859296378875925825850146932796014364220543721061212665927005328811074654429380565797281117049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (150227136191692859296378875925825850146932796014364220543721061212665927005328811074654429380565797281117049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F00AtanP4 * (q11EdgeS001G038082F00AtanDown ^ 2)) = q11EdgeS001G038082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F00AtanDown ^ 2) 4 q11EdgeS001G038082F00AtanP4 q11EdgeS001G038082F00AtanP5 q11EdgeS001G038082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5f76c4d892062f40 : q11EdgeS001G038082F00AtanP6 = N3.frac (409353083341361595679123495434354788996378335873817155476129750256671104805635503308319658887805243963481854791845899361330837841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanP6_exact : (q11EdgeS001G038082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G038082F00AtanP6 = N3.frac (409353083341361595679123495434354788996378335873817155476129750256671104805635503308319658887805243963481854791845899361330837841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f76c4d892062f40
  have hBridge2 : q11EdgeS001G038082F00AtanP5 = N3.frac (150227136191692859296378875925825850146932796014364220543721061212665927005328811074654429380565797281117049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b790e70ebdb52505
  have hBridge3 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52200521147 : Int) * (52200521147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2724894408018394195609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F00AtanDown ^ 2) = (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanDown) := pow_two q11EdgeS001G038082F00AtanDown
  have hBridge10 : (q11EdgeS001G038082F00AtanDown ^ 2) = N3.frac (2724894408018394195609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150227136191692859296378875925825850146932796014364220543721061212665927005328811074654429380565797281117049 : Int) * (2724894408018394195609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (409353083341361595679123495434354788996378335873817155476129750256671104805635503308319658887805243963481854791845899361330837841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F00AtanP5 * (q11EdgeS001G038082F00AtanDown ^ 2)) = N3.frac (409353083341361595679123495434354788996378335873817155476129750256671104805635503308319658887805243963481854791845899361330837841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (409353083341361595679123495434354788996378335873817155476129750256671104805635503308319658887805243963481854791845899361330837841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (409353083341361595679123495434354788996378335873817155476129750256671104805635503308319658887805243963481854791845899361330837841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F00AtanP5 * (q11EdgeS001G038082F00AtanDown ^ 2)) = q11EdgeS001G038082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F00AtanDown ^ 2) 5 q11EdgeS001G038082F00AtanP5 q11EdgeS001G038082F00AtanP6 q11EdgeS001G038082F00AtanP5_exact hBridge19
def q11EdgeS001G038082F00AtanSeries : QI := ⟨((7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773 : Rat) / (45045 * 2 ^ 520)), ((7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G038082F00AtanShifted : QI := ⟨((7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773 : Rat) / (45045 * 2 ^ 520)), ((7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G038082F00AtanPositive : QI := ⟨((4492372747302102404575335383423039875531917599010858512790756928879584766667937937444264779992312321652188518898804307318175407034303995726906364186313104900840481413470218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4492372747304784505106062098159373916006716925705518187096250428437295346761329874861442855893640667486086174958054225894645193371312800065943714088025785989562204831914530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G038082F00AtanValue : QI := ⟨((418736867929 : Rat) / 274877906944), ((837473735859 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_bccf32f88b2502b7 : q11EdgeS001G038082F00AtanSeries.lo = N3.frac (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19aacb0a480dd615 : q11EdgeS001G038082F00AtanSeries.hi = N3.frac (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanSeries_exact : atser q11EdgeS001G038082F00AtanRatio = q11EdgeS001G038082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082F00AtanRatio q11EdgeS001G038082F00AtanDown q11EdgeS001G038082F00AtanUp q11EdgeS001G038082F00AtanH0 q11EdgeS001G038082F00AtanP6 q11EdgeS001G038082F00AtanSeries
    q11EdgeS001G038082F00AtanDown_exact q11EdgeS001G038082F00AtanUp_exact q11EdgeS001G038082F00AtanH0_exact q11EdgeS001G038082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F00AtanDown = N3.frac (52200521147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082F00AtanUp = N3.frac (13050130287) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G038082F00AtanH0 = N3.frac (8940782412681199726630781880135692986361177173809999441728267570535470945475126385004035816601894120454862777755104883321373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_838d56e5d29a0ee1
  have hBridge7 : q11EdgeS001G038082F00AtanP6 = N3.frac (409353083341361595679123495434354788996378335873817155476129750256671104805635503308319658887805243963481854791845899361330837841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f76c4d892062f40
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (52200521147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52200521147 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (52200521147 : Int) * (8940782412681199726630781880135692986361177173809999441728267570535470945475126385004035816601894120454862777755104883321373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (466713501403890647299320748595167660964046211641282570417994625543411165202878418822900835324872587715059029689188513649020298883574831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanH0) = N3.frac (466713501403890647299320748595167660964046211641282570417994625543411165202878418822900835324872587715059029689188513649020298883574831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52200521147 : Int) * (409353083341361595679123495434354788996378335873817155476129750256671104805635503308319658887805243963481854791845899361330837841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21368444283550399395021749849845595113306170228193861148043097881989188684230429415219928814808704137933228656812535152776384194782348323627 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanP6) = N3.frac (21368444283550399395021749849845595113306170228193861148043097881989188684230429415219928814808704137933228656812535152776384194782348323627) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21368444283550399395021749849845595113306170228193861148043097881989188684230429415219928814808704137933228656812535152776384194782348323627 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21368444283550399395021749849845595113306170228193861148043097881989188684230429415219928814808704137933228656812535152776384194782348323627 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanP6) / (13 : Rat)) = N3.frac (21368444283550399395021749849845595113306170228193861148043097881989188684230429415219928814808704137933228656812535152776384194782348323627) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((466713501403890647299320748595167660964046211641282570417994625543411165202878418822900835324872587715059029689188513649020298883574831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21368444283550399395021749849845595113306170228193861148043097881989188684230429415219928814808704137933228656812535152776384194782348323627 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanH0) - ((q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanP6) / (13 : Rat))) = N3.frac (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((466713501403890647299320748595167660964046211641282570417994625543411165202878418822900835324872587715059029689188513649020298883574831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21368444283550399395021749849845595113306170228193861148043097881989188684230429415219928814808704137933228656812535152776384194782348323627 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7334886028728854575985027898853423450228534831751893824897011911398237510737467796204210262534307356874179979492722391607486556650597631504690520599487081498883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanH0) + ((q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanP6) / (13 : Rat))) = N3.frac (7334886028728854575985027898853423450228534831751893824897011911398237510737467796204210262534307356874179979492722391607486556650597631504690520599487081498883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13050130287 : Int) * 1099511627776 - (52200521147 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G038082F00AtanUp - q11EdgeS001G038082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7334886028728854575985027898853423450228534831751893824897011911398237510737467796204210262534307356874179979492722391607486556650597631504690520599487081498883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanH0) + ((q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G038082F00AtanUp - q11EdgeS001G038082F00AtanDown)) = N3.frac (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082F00AtanSeries.lo = N3.frac (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bccf32f88b2502b7
  have hBridge52 : q11EdgeS001G038082F00AtanSeries.hi = N3.frac (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19aacb0a480dd615
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanH0) - ((q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanP6) / (13 : Rat))) = q11EdgeS001G038082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanH0) + ((q11EdgeS001G038082F00AtanDown * q11EdgeS001G038082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G038082F00AtanUp - q11EdgeS001G038082F00AtanDown)) = q11EdgeS001G038082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_49bcf6ccd469756e : q11EdgeS001G038082F00AtanShifted.lo = N3.frac (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f47eb29d8c63e96 : q11EdgeS001G038082F00AtanShifted.hi = N3.frac (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanShifted_exact : atanS q11EdgeS001G038082F00AtanReduced = q11EdgeS001G038082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082F00AtanReduced q11EdgeS001G038082F00AtanRatio q11EdgeS001G038082F00AtanIndex q11EdgeS001G038082F00AtanSeries q11EdgeS001G038082F00AtanShifted
    q11EdgeS001G038082F00AtanIndex_exact q11EdgeS001G038082F00AtanRatio_exact q11EdgeS001G038082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F00AtanSeries.lo = N3.frac (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bccf32f88b2502b7
  have hBridge5 : q11EdgeS001G038082F00AtanSeries.hi = N3.frac (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19aacb0a480dd615
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082F00AtanSeries.lo) = N3.frac (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082F00AtanSeries.hi) = N3.frac (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082F00AtanShifted.lo = N3.frac (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49bcf6ccd469756e
  have hBridge17 : q11EdgeS001G038082F00AtanShifted.hi = N3.frac (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f47eb29d8c63e96
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082F00AtanSeries.lo) = q11EdgeS001G038082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082F00AtanSeries.hi) = q11EdgeS001G038082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_045257203a22b97f : q11EdgeS001G038082F00AtanPositive.lo = N3.frac (4492372747302102404575335383423039875531917599010858512790756928879584766667937937444264779992312321652188518898804307318175407034303995726906364186313104900840481413470218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9239eab002f8523 : q11EdgeS001G038082F00AtanPositive.hi = N3.frac (4492372747304784505106062098159373916006716925705518187096250428437295346761329874861442855893640667486086174958054225894645193371312800065943714088025785989562204831914530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F00AtanPositive_exact : atanP q11EdgeS001G038082F00AtanMagnitude = q11EdgeS001G038082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082F00AtanMagnitude q11EdgeS001G038082F00AtanReduced q11EdgeS001G038082F00AtanShifted q11EdgeS001G038082F00AtanPositive
    q11EdgeS001G038082F00AtanReduced_exact q11EdgeS001G038082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F00AtanMagnitude = N3.frac (519226987220227561563) (24650871025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24650871025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24650871024999999999 rfl
  have hInt7 : (1 : Int) * 24650871025000000000 < (519226987220227561563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494576116195227561562 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082F00AtanShifted.lo = N3.frac (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49bcf6ccd469756e
  have hBridge24 : q11EdgeS001G038082F00AtanShifted.hi = N3.frac (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f47eb29d8c63e96
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7334886028869473739434011768916007497444568007994339428233355536888688235983792666179346604892626545286674975333616795719850317978923085569164061411108922476803 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4492372747302102404575335383423039875531917599010858512790756928879584766667937937444264779992312321652188518898804307318175407034303995726906364186313104900840481413470218057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082F00AtanShifted.hi) = N3.frac (4492372747302102404575335383423039875531917599010858512790756928879584766667937937444264779992312321652188518898804307318175407034303995726906364186313104900840481413470218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7334886028728854427901709013849155642727808372321919689685252230014779754798799474019132680817431509400073292868402715730211964939729022764348050757813198763773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4492372747304784505106062098159373916006716925705518187096250428437295346761329874861442855893640667486086174958054225894645193371312800065943714088025785989562204831914530999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082F00AtanShifted.lo) = N3.frac (4492372747304784505106062098159373916006716925705518187096250428437295346761329874861442855893640667486086174958054225894645193371312800065943714088025785989562204831914530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082F00AtanPositive.lo = N3.frac (4492372747302102404575335383423039875531917599010858512790756928879584766667937937444264779992312321652188518898804307318175407034303995726906364186313104900840481413470218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_045257203a22b97f
  have hBridge46 : q11EdgeS001G038082F00AtanPositive.hi = N3.frac (4492372747304784505106062098159373916006716925705518187096250428437295346761329874861442855893640667486086174958054225894645193371312800065943714088025785989562204831914530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9239eab002f8523
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4492372747302102404575335383423039875531917599010858512790756928879584766667937937444264779992312321652188518898804307318175407034303995726906364186313104900840481413470218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4492372747302102404575335383423039875531917599010858512790756928879584766667937937444264779992312321652188518898804307318175407034303995726906364186313104900840481413470218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082F00AtanShifted.hi) = q11EdgeS001G038082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4492372747304784505106062098159373916006716925705518187096250428437295346761329874861442855893640667486086174958054225894645193371312800065943714088025785989562204831914530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4492372747304784505106062098159373916006716925705518187096250428437295346761329874861442855893640667486086174958054225894645193371312800065943714088025785989562204831914530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082F00AtanShifted.lo) = q11EdgeS001G038082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082F00AtanValue_exact : atanI q11EdgeS001G038082F00AtanArgument = q11EdgeS001G038082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082F00AtanArgument q11EdgeS001G038082F00AtanMagnitude q11EdgeS001G038082F00AtanPositive q11EdgeS001G038082F00AtanValue
    q11EdgeS001G038082F00AtanMagnitude_exact q11EdgeS001G038082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F00AtanArgument = N3.frac (519226987220227561563) (24650871025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24650871025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24650871024999999999 rfl
  have hInt7 : (0 : Int) * 24650871025000000000 ≤ (519226987220227561563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519226987220227561563 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082F00AtanPositive.lo = N3.frac (4492372747302102404575335383423039875531917599010858512790756928879584766667937937444264779992312321652188518898804307318175407034303995726906364186313104900840481413470218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_045257203a22b97f
  have hBridge10 : q11EdgeS001G038082F00AtanPositive.hi = N3.frac (4492372747304784505106062098159373916006716925705518187096250428437295346761329874861442855893640667486086174958054225894645193371312800065943714088025785989562204831914530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9239eab002f8523
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1674947471716 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4492372747302102404575335383423039875531917599010858512790756928879584766667937937444264779992312321652188518898804307318175407034303995726906364186313104900840481413470218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1215820483193862643470010054900471554932031448792152045918597237764063110854821311643013868006803536725798900609984108113986158067359913321190574563586095040112748749737951232 rfl
  have hInt13 : (4492372747302102404575335383423039875531917599010858512790756928879584766667937937444264779992312321652188518898804307318175407034303995726906364186313104900840481413470218057 : Int) * 1099511627776 < ((1674947471716 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1733177115459771567224872542971512521299941370488045022926899955753743826326149994851324158169603518451434913120534759858217668354828237280553095941682743359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G038082F00AtanPositive.lo) = N3.frac (1674947471716) 1099511627776 := root129_rdn_cert (1674947471716 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1674947471718 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4492372747304784505106062098159373916006716925705518187096250428437295346761329874861442855893640667486086174958054225894645193371312800065943714088025785989562204831914530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1215823604938432056730574950354163079694126851491114974758196014628847384389637423877883730308676413845432562489220747229257301303620134012830498179911247545878453218101428223 rfl
  have hInt17 : (4492372747304784505106062098159373916006716925705518187096250428437295346761329874861442855893640667486086174958054225894645193371312800065943714088025785989562204831914530999 : Int) * 1099511627776 ≤ (1674947471718 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1733173993715202153964307647517820996537845967789082094087301178888959552791333882616454295867730641331801251241298120742946525118568016588913172325357590854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G038082F00AtanPositive.hi) = N3.frac (1674947471718) 1099511627776 := root129_rup_cert (1674947471718 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082F00AtanValue.lo = N3.frac (418736867929) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G038082F00AtanValue.hi = N3.frac (837473735859) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674947471716 : Int) * 274877906944 = (418736867929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082F00AtanPositive.lo) = q11EdgeS001G038082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674947471718 : Int) * 549755813888 = (837473735859 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082F00AtanPositive.hi) = q11EdgeS001G038082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082F00 : EV := ⟨⟨((436959564465 : Rat) / 1099511627776), ((436959564469 : Rat) / 1099511627776)⟩, ⟨((2341631887333 : Rat) / 2199023255552), ((2341631887335 : Rat) / 2199023255552)⟩, ⟨((418736867929 : Rat) / 274877906944), ((837473735859 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G038082F00AtU_exact : edge q11EdgeS001G038082F00U q11EdgeS001G038082Y = q11EdgeS001G038082F00 := by
  refine q11Edge082_exact q11EdgeS001G038082F00U q11EdgeS001G038082Y q11EdgeS001G038082F00LogArgument q11EdgeS001G038082F00AtanArgument q11EdgeS001G038082F00LogValue q11EdgeS001G038082F00AtanValue q11EdgeS001G038082F00
    q11EdgeS001G038082F00LogArgument_exact q11EdgeS001G038082F00AtanArgument_exact q11EdgeS001G038082F00LogValue_exact q11EdgeS001G038082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F00U = N3.frac (3634588910541592930941) (1254542340027424045000) := rfl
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
  have hInt18 : (0 : Int) * 1254542340027424045000 ≤ (3634588910541592930941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3634588910541592930941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082F00LogValue.lo = N3.frac (2341631887333) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G038082F00LogValue.hi = N3.frac (2341631887335) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2341631887333 : Int) * (2199023255552 : Int) = (2341631887333 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.lo) = N3.frac (2341631887333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2341631887335 : Int) * (2199023255552 : Int) = (2341631887335 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.hi) = N3.frac (2341631887335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082F00AtanValue.lo = N3.frac (418736867929) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G038082F00AtanValue.hi = N3.frac (837473735859) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2341631887333 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (142608631781 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.lo) - (1 : Rat)) = N3.frac (142608631781) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3634588910541592930941 : Int) * (142608631781 : Int) * (2758767780794930184396304547840000 : Int) = (518323751618731975573757630835921 : Int) * 1254542340027424045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.lo) - (1 : Rat))) = N3.frac (518323751618731975573757630835921) (2758767780794930184396304547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077643664373019603279806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (418736867929 : Int) * (1077643664373019603279806464 : Int) = (225798748978473953126796875 : Int) * 250908468005484809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082F00AtanValue.lo) = N3.frac (225798748978473953126796875) (1077643664373019603279806464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077643664373019603279806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((518323751618731975573757630835921 : Int) * 1077643664373019603279806464 + (225798748978473953126796875 : Int) * 2758767780794930184396304547840000) * (2758767780794930184396304547840000 : Int) = (1096368549003625295578357630835921 : Int) * 2758767780794930184396304547840000 * 1077643664373019603279806464 := rfl
  have hBridge57 : ((q11EdgeS001G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F00AtanValue.lo)) = N3.frac (1096368549003625295578357630835921) (2758767780794930184396304547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2341631887335 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (142608631783 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.hi) - (1 : Rat)) = N3.frac (142608631783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3634588910541592930941 : Int) * (142608631783 : Int) * (2758767780794930184396304547840000 : Int) = (518323751626001153394840816697803 : Int) * 1254542340027424045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.hi) - (1 : Rat))) = N3.frac (518323751626001153394840816697803) (2758767780794930184396304547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (837473735859 : Int) * (2155287328746039206559612928 : Int) = (451597497957487144057265625 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082F00AtanValue.hi) = N3.frac (451597497957487144057265625) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((518323751626001153394840816697803 : Int) * 2155287328746039206559612928 + (451597497957487144057265625 : Int) * 2758767780794930184396304547840000) * (2758767780794930184396304547840000 : Int) = (1096368549011584697788140816697803 : Int) * 2758767780794930184396304547840000 * 2155287328746039206559612928 := rfl
  have hBridge77 : ((q11EdgeS001G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F00AtanValue.hi)) = N3.frac (1096368549011584697788140816697803) (2758767780794930184396304547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2758767780794930184396304547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (436959564465 : Int) * 2758767780794930184396304547840000 ≤ (1096368549003625295578357630835921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1159986812637759857409233776541696 rfl
  have hInt80 : (1096368549003625295578357630835921 : Int) * 1099511627776 < ((436959564465 : Int)+1) * 2758767780794930184396304547840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1598780968157170326987070771298303 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F00AtanValue.lo))) = N3.frac (436959564465) 1099511627776 := root129_rdn_cert (436959564465 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2758767780794930184396304547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((436959564469 : Int)-1) * 2758767780794930184396304547840000 < (1096368549011584697788140816697803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1635138750055571423253347463856127 rfl
  have hInt84 : (1096368549011584697788140816697803 : Int) * 1099511627776 ≤ (436959564469 : Int) * 2758767780794930184396304547840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1123629030739358761142957083983872 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F00AtanValue.hi))) = N3.frac (436959564469) 1099511627776 := root129_rup_cert (436959564469 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082F00.g.lo = N3.frac (436959564465) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (436959564465 : Int) * 1099511627776 = (436959564465 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F00AtanValue.lo))) = q11EdgeS001G038082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082F00.g.hi = N3.frac (436959564469) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (436959564469 : Int) * 1099511627776 = (436959564469 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F00AtanValue.hi))) = q11EdgeS001G038082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082F00.l.lo = N3.frac (2341631887333) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2341631887333 : Int) * 2199023255552 = (2341631887333 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.lo) = q11EdgeS001G038082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082F00.l.hi = N3.frac (2341631887335) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2341631887335 : Int) * 2199023255552 = (2341631887335 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F00LogValue.hi) = q11EdgeS001G038082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082F00.a.lo = N3.frac (418736867929) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (418736867929 : Int) * 274877906944 = (418736867929 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G038082F00AtanValue.lo = q11EdgeS001G038082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082F00.a.hi = N3.frac (837473735859) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (837473735859 : Int) * 549755813888 = (837473735859 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G038082F00AtanValue.hi = q11EdgeS001G038082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082F00_exact : edge (q11EdgeS001G038082X + frequencyEdge 0) q11EdgeS001G038082Y = q11EdgeS001G038082F00 := by
  rw [q11EdgeS001G038082F00U_exact]
  exact q11EdgeS001G038082F00AtU_exact

end Li2Lean.P0.Q11Data
end
