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
def q11EdgeS001G038082E2U : Rat := ((498233060473032818441 : Rat) / 1254542340027424045000)
def q11EdgeS001G038082E2LogArgument : Rat := ((278011789220592820428952766242236069670481 : Rat) / 1573876482921484851173882678244162025000000)
def q11EdgeS001G038082E2AtanArgument : Rat := ((498233060473032818441 : Rat) / 172556097175000000000)
theorem q11EdgeS001G038082E2U_exact : q11EdgeS001G038082X - 2 = q11EdgeS001G038082E2U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 1 - (2 : Int) * 1254542340027424045000) * (1254542340027424045000 : Int) = (498233060473032818441 : Int) * 1254542340027424045000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082X - (2 : Rat)) = N3.frac (498233060473032818441) (1254542340027424045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082E2U = N3.frac (498233060473032818441) (1254542340027424045000) := rfl
  have hInt9 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (498233060473032818441 : Int) * 1254542340027424045000 = (498233060473032818441 : Int) * 1254542340027424045000 := rfl
  have hBridge12 : (q11EdgeS001G038082X - (2 : Rat)) = q11EdgeS001G038082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082E2LogArgument_exact : q11EdgeS001G038082E2U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082E2LogArgument := by
  have hBridge1 : q11EdgeS001G038082E2U = N3.frac (498233060473032818441) (1254542340027424045000) := rfl
  have hInt2 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498233060473032818441 : Int) * (498233060473032818441 : Int) * (1573876482921484851173882678244162025000000 : Int) = (248236182548324777448327766242236069670481 : Int) * 1254542340027424045000 * 1254542340027424045000 := rfl
  have hBridge6 : (q11EdgeS001G038082E2U * q11EdgeS001G038082E2U) = N3.frac (248236182548324777448327766242236069670481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2U ^ 2) = (q11EdgeS001G038082E2U * q11EdgeS001G038082E2U) := pow_two q11EdgeS001G038082E2U
  have hBridge8 : (q11EdgeS001G038082E2U ^ 2) = N3.frac (248236182548324777448327766242236069670481) (1573876482921484851173882678244162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((248236182548324777448327766242236069670481 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 1573876482921484851173882678244162025000000) * (1573876482921484851173882678244162025000000 : Int) = (278011789220592820428952766242236069670481 : Int) * 1573876482921484851173882678244162025000000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082E2U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (278011789220592820428952766242236069670481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082E2LogArgument = N3.frac (278011789220592820428952766242236069670481) (1573876482921484851173882678244162025000000) := rfl
  have hInt23 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278011789220592820428952766242236069670481 : Int) * 1573876482921484851173882678244162025000000 = (278011789220592820428952766242236069670481 : Int) * 1573876482921484851173882678244162025000000 := rfl
  have hBridge26 : ((q11EdgeS001G038082E2U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082E2AtanArgument_exact : q11EdgeS001G038082E2U / q11EdgeS001G038082Y = q11EdgeS001G038082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G038082E2U = N3.frac (498233060473032818441) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (498233060473032818441 : Int) * 250908468005484809 * (172556097175000000000 : Int) = (498233060473032818441 : Int) * 1254542340027424045000 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082E2U / q11EdgeS001G038082Y) = N3.frac (498233060473032818441) (172556097175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082E2AtanArgument = N3.frac (498233060473032818441) (172556097175000000000) := rfl
  have hInt10 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (498233060473032818441 : Int) * 172556097175000000000 = (498233060473032818441 : Int) * 172556097175000000000 := rfl
  have hBridge13 : (q11EdgeS001G038082E2U / q11EdgeS001G038082Y) = q11EdgeS001G038082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082E2LogK : Int := -2
def q11EdgeS001G038082E2LogDown : Rat := ((776877215521 : Rat) / 1099511627776)
def q11EdgeS001G038082E2LogUp : Rat := ((388438607761 : Rat) / 549755813888)
def q11EdgeS001G038082E2LogY : Rat := ((-322634412255 : Rat) / 1876388843297)
theorem q11EdgeS001G038082E2LogK_exact : logRed q11EdgeS001G038082E2LogArgument = q11EdgeS001G038082E2LogK := by
  have hBridge1 : q11EdgeS001G038082E2LogArgument = N3.frac (278011789220592820428952766242236069670481) (1573876482921484851173882678244162025000000) := rfl
  have hInt2 : (1573876482921484851173882678244162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (75578259301288876252529117500990915527921 : Int) * 278011789220592820428952766242236069670481 + (-13350251638252243247598467002035775979465 : Int) * 1573876482921484851173882678244162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082E2LogArgument.num = (278011789220592820428952766242236069670481 : Int) ∧ q11EdgeS001G038082E2LogArgument.den = (1573876482921484851173882678244162025000000 : Nat) := N3.canonical hInt2 (75578259301288876252529117500990915527921) (-13350251638252243247598467002035775979465) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 278011789220592820428952766242236069670481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (278011789220592820428952766242236069670481 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 278011789220592820428952766242236069670481 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1573876482921484851173882678244162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573876482921484851173882678244162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573876482921484851173882678244162025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196734560365185606396735334780520253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278011789220592820428952766242236069670481 : Int) * 8 * (196734560365185606396735334780520253125000 : Int) = (278011789220592820428952766242236069670481 : Int) * 1573876482921484851173882678244162025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G038082E2LogArgument / pow2z (-3 : Int)) = N3.frac (278011789220592820428952766242236069670481) (196734560365185606396735334780520253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (196734560365185606396735334780520253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196734560365185606396735334780520253124999 rfl
  have hInt42 : (4 : Int) * 196734560365185606396735334780520253125000 < (278011789220592820428952766242236069670481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47097126201036035699916959604627196511442 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G038082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G038082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 278011789220592820428952766242236069670481 : Int) - (Nat.log2 1573876482921484851173882678244162025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G038082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G038082E2LogDown_exact : rdn (q11EdgeS001G038082E2LogArgument / pow2z q11EdgeS001G038082E2LogK) = q11EdgeS001G038082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G038082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G038082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G038082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G038082E2LogArgument = N3.frac (278011789220592820428952766242236069670481) (1573876482921484851173882678244162025000000) := rfl
  have hInt11 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (278011789220592820428952766242236069670481 : Int) * 4 * (393469120730371212793470669561040506250000 : Int) = (278011789220592820428952766242236069670481 : Int) * 1573876482921484851173882678244162025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082E2LogArgument / pow2z q11EdgeS001G038082E2LogK) = N3.frac (278011789220592820428952766242236069670481) (393469120730371212793470669561040506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (393469120730371212793470669561040506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (776877215521 : Int) * 393469120730371212793470669561040506250000 ≤ (278011789220592820428952766242236069670481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345256717849456751854363846458910740630256 rfl
  have hInt19 : (278011789220592820428952766242236069670481 : Int) * 1099511627776 < ((776877215521 : Int)+1) * 393469120730371212793470669561040506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48212402880914460939106823102129765619743 rfl
  have hBridge20 : (rdn (q11EdgeS001G038082E2LogArgument / pow2z q11EdgeS001G038082E2LogK)) = N3.frac (776877215521) 1099511627776 := root129_rdn_cert (776877215521 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G038082E2LogDown = N3.frac (776877215521) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (776877215521 : Int) * 1099511627776 = (776877215521 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G038082E2LogArgument / pow2z q11EdgeS001G038082E2LogK)) = q11EdgeS001G038082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G038082E2LogUp_exact : rup (q11EdgeS001G038082E2LogArgument / pow2z q11EdgeS001G038082E2LogK) = q11EdgeS001G038082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G038082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G038082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G038082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G038082E2LogArgument = N3.frac (278011789220592820428952766242236069670481) (1573876482921484851173882678244162025000000) := rfl
  have hInt18 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (278011789220592820428952766242236069670481 : Int) * 4 * (393469120730371212793470669561040506250000 : Int) = (278011789220592820428952766242236069670481 : Int) * 1573876482921484851173882678244162025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G038082E2LogArgument / pow2z q11EdgeS001G038082E2LogK) = N3.frac (278011789220592820428952766242236069670481) (393469120730371212793470669561040506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (393469120730371212793470669561040506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((776877215522 : Int)-1) * 393469120730371212793470669561040506250000 < (278011789220592820428952766242236069670481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345256717849456751854363846458910740630255 rfl
  have hInt26 : (278011789220592820428952766242236069670481 : Int) * 1099511627776 ≤ (776877215522 : Int) * 393469120730371212793470669561040506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48212402880914460939106823102129765619744 rfl
  have hBridge27 : (rup (q11EdgeS001G038082E2LogArgument / pow2z q11EdgeS001G038082E2LogK)) = N3.frac (776877215522) 1099511627776 := root129_rup_cert (776877215522 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G038082E2LogUp = N3.frac (388438607761) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (776877215522 : Int) * 549755813888 = (388438607761 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G038082E2LogArgument / pow2z q11EdgeS001G038082E2LogK)) = q11EdgeS001G038082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G038082E2LogY_exact : logCoordinate q11EdgeS001G038082E2LogDown = q11EdgeS001G038082E2LogY := by
  have hBridge1 : q11EdgeS001G038082E2LogDown = N3.frac (776877215521) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((776877215521 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-322634412255 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082E2LogDown - (1 : Rat)) = N3.frac (-322634412255) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((776877215521 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1876388843297 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082E2LogDown + (1 : Rat)) = N3.frac (1876388843297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-322634412255 : Int) * 1099511627776 * (1876388843297 : Int) = (-322634412255 : Int) * 1099511627776 * (1876388843297 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082E2LogDown - (1 : Rat)) / (q11EdgeS001G038082E2LogDown + (1 : Rat))) = N3.frac (-322634412255) (1876388843297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082E2LogDown = ((q11EdgeS001G038082E2LogDown - (1 : Rat)) / (q11EdgeS001G038082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082E2LogDown = N3.frac (-322634412255) (1876388843297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt23 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-322634412255 : Int) * 1876388843297 = (-322634412255 : Int) * 1876388843297 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082E2LogDown = q11EdgeS001G038082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082E2LogH0 : Rat := ((42077985852569281420807156133503089942164930491918621571994911262539263566265678822410892463372423227524868450802869548814748 : Rat) / 41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773)
def q11EdgeS001G038082E2LogH1 : Rat := ((12046847922927886046719170697653864300865375475982181623889684749337670264932388649037838537427572717 : Rat) / 35497250570332355372494486123437845156342880119405311171811984596866862289067278996923503838667554791)
def q11EdgeS001G038082E2LogH2 : Rat := ((3433326294271400641656434145029046628239980106765209729842846388189798362208 : Rat) / 16803423832864651490120397990098338332072787802440316916224687658424460441665)
def q11EdgeS001G038082E2LogH3 : Rat := ((139570485702795120327724375126185083073906024836791 : Rat) / 954513539962563227700585385051063013160537523743437)
def q11EdgeS001G038082E2LogH4 : Rat := ((39666022679484153487797524 : Rat) / 348562674033695908561190691)
def q11EdgeS001G038082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082E2LogP1 : Rat := ((104092963971129294185025 : Rat) / 3520835091249453621830209)
def q11EdgeS001G038082E2LogP2 : Rat := ((10835345148294821318727950982454831278934250625 : Rat) / 12396279739773548411695914091572246924162824983681)
def q11EdgeS001G038082E2LogP3 : Rat := ((1127883192136203434736644675858157731644951447070092914260118471890625 : Rat) / 43645256708739354519793241532722956706682565720624199782401786125777819329)
def q11EdgeS001G038082E2LogP4 : Rat := ((117404704482676123394898650029424066515421103340322431885705526304102693596354921730312890625 : Rat) / 153667751386720153127681758110120541802350130387035979098753180073016719866092116869798717916309761)
def q11EdgeS001G038082E2LogP5 : Rat := ((12221003673756287651791323956314747202868063502847483416952920233539942843980052942684432698300757139906611337890625 : Rat) / 541038811475761203670756801157078487321841955953024857914488306590874260060329790153038855802588753734363019641676191370049)
def q11EdgeS001G038082E2LogP6 : Rat := ((1272120495103351993482812328387467988736415836010426871842100908608377306338204304786320662559375762647801158396493610481213868261962890625 : Rat) / 1904908433171757632893738832664220350201245320850939309523803152273901105894650074457733536974515474276719473317061314662061922209903023158566010241)
theorem q11EdgeS001G038082E2LogH6_exact : hsum (q11EdgeS001G038082E2LogY ^ 2) 6 0 = q11EdgeS001G038082E2LogH6 := by
  have hBridge1 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt2 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge6 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge8 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082E2LogH5_exact : hsum (q11EdgeS001G038082E2LogY ^ 2) 5 1 = q11EdgeS001G038082E2LogH5 := by
  have hBridge1 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt2 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge6 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge8 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104092963971129294185025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3520835091249453621830209 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH6)) = q11EdgeS001G038082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082E2LogY ^ 2) 5 0 q11EdgeS001G038082E2LogH6 q11EdgeS001G038082E2LogH5 q11EdgeS001G038082E2LogH6_exact hBridge32
theorem q11EdgeS001G038082E2LogH4_exact : hsum (q11EdgeS001G038082E2LogY ^ 2) 4 2 = q11EdgeS001G038082E2LogH4 := by
  have hBridge1 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt2 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge6 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge8 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E2LogH4 = N3.frac (39666022679484153487797524) (348562674033695908561190691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38729186003743989840132299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104092963971129294185025 : Int) * (1 : Int) * (38729186003743989840132299 : Int) = (104092963971129294185025 : Int) * 3520835091249453621830209 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH5) = N3.frac (104092963971129294185025) (38729186003743989840132299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38729186003743989840132299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (348562674033695908561190691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38729186003743989840132299 + (104092963971129294185025 : Int) * 9) * (348562674033695908561190691 : Int) = (39666022679484153487797524 : Int) * 9 * 38729186003743989840132299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH5)) = N3.frac (39666022679484153487797524) (348562674033695908561190691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348562674033695908561190691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (348562674033695908561190691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39666022679484153487797524 : Int) * 348562674033695908561190691 = (39666022679484153487797524 : Int) * 348562674033695908561190691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH5)) = q11EdgeS001G038082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082E2LogY ^ 2) 4 1 q11EdgeS001G038082E2LogH5 q11EdgeS001G038082E2LogH4 q11EdgeS001G038082E2LogH5_exact hBridge32
theorem q11EdgeS001G038082E2LogH3_exact : hsum (q11EdgeS001G038082E2LogY ^ 2) 3 3 = q11EdgeS001G038082E2LogH3 := by
  have hBridge1 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt2 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge6 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge8 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E2LogH3 = N3.frac (139570485702795120327724375126185083073906024836791) (954513539962563227700585385051063013160537523743437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082E2LogH4 = N3.frac (39666022679484153487797524) (348562674033695908561190691) := rfl
  have hInt19 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (348562674033695908561190691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136359077137509032528655055007294716165791074820491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104092963971129294185025 : Int) * (39666022679484153487797524 : Int) * (136359077137509032528655055007294716165791074820491 : Int) = (458772652183726828438474302698623844016421430900 : Int) * 3520835091249453621830209 * 348562674033695908561190691 := rfl
  have hBridge23 : ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH4) = N3.frac (458772652183726828438474302698623844016421430900) (136359077137509032528655055007294716165791074820491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136359077137509032528655055007294716165791074820491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (954513539962563227700585385051063013160537523743437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136359077137509032528655055007294716165791074820491 + (458772652183726828438474302698623844016421430900 : Int) * 7) * (954513539962563227700585385051063013160537523743437 : Int) = (139570485702795120327724375126185083073906024836791 : Int) * 7 * 136359077137509032528655055007294716165791074820491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH4)) = N3.frac (139570485702795120327724375126185083073906024836791) (954513539962563227700585385051063013160537523743437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (954513539962563227700585385051063013160537523743437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (954513539962563227700585385051063013160537523743437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139570485702795120327724375126185083073906024836791 : Int) * 954513539962563227700585385051063013160537523743437 = (139570485702795120327724375126185083073906024836791 : Int) * 954513539962563227700585385051063013160537523743437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH4)) = q11EdgeS001G038082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082E2LogY ^ 2) 3 2 q11EdgeS001G038082E2LogH4 q11EdgeS001G038082E2LogH3 q11EdgeS001G038082E2LogH4_exact hBridge32
theorem q11EdgeS001G038082E2LogH2_exact : hsum (q11EdgeS001G038082E2LogY ^ 2) 2 4 = q11EdgeS001G038082E2LogH2 := by
  have hBridge1 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt2 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge6 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge8 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E2LogH2 = N3.frac (3433326294271400641656434145029046628239980106765209729842846388189798362208) (16803423832864651490120397990098338332072787802440316916224687658424460441665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082E2LogH3 = N3.frac (139570485702795120327724375126185083073906024836791) (954513539962563227700585385051063013160537523743437) := rfl
  have hInt19 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (954513539962563227700585385051063013160537523743437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3360684766572930298024079598019667666414557560488063383244937531684892088333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104092963971129294185025 : Int) * (139570485702795120327724375126185083073906024836791 : Int) * (3360684766572930298024079598019667666414557560488063383244937531684892088333 : Int) = (14528305539694068726470909401875792365084509255429269319581771300981254775 : Int) * 3520835091249453621830209 * 954513539962563227700585385051063013160537523743437 := rfl
  have hBridge23 : ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH3) = N3.frac (14528305539694068726470909401875792365084509255429269319581771300981254775) (3360684766572930298024079598019667666414557560488063383244937531684892088333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3360684766572930298024079598019667666414557560488063383244937531684892088333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16803423832864651490120397990098338332072787802440316916224687658424460441665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3360684766572930298024079598019667666414557560488063383244937531684892088333 + (14528305539694068726470909401875792365084509255429269319581771300981254775 : Int) * 5) * (16803423832864651490120397990098338332072787802440316916224687658424460441665 : Int) = (3433326294271400641656434145029046628239980106765209729842846388189798362208 : Int) * 5 * 3360684766572930298024079598019667666414557560488063383244937531684892088333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH3)) = N3.frac (3433326294271400641656434145029046628239980106765209729842846388189798362208) (16803423832864651490120397990098338332072787802440316916224687658424460441665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16803423832864651490120397990098338332072787802440316916224687658424460441665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16803423832864651490120397990098338332072787802440316916224687658424460441665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3433326294271400641656434145029046628239980106765209729842846388189798362208 : Int) * 16803423832864651490120397990098338332072787802440316916224687658424460441665 = (3433326294271400641656434145029046628239980106765209729842846388189798362208 : Int) * 16803423832864651490120397990098338332072787802440316916224687658424460441665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH3)) = q11EdgeS001G038082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082E2LogY ^ 2) 2 3 q11EdgeS001G038082E2LogH3 q11EdgeS001G038082E2LogH2 q11EdgeS001G038082E2LogH3_exact hBridge32
theorem q11EdgeS001G038082E2LogH1_exact : hsum (q11EdgeS001G038082E2LogY ^ 2) 1 5 = q11EdgeS001G038082E2LogH1 := by
  have hBridge1 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt2 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge6 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge8 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E2LogH1 = N3.frac (12046847922927886046719170697653864300865375475982181623889684749337670264932388649037838537427572717) (35497250570332355372494486123437845156342880119405311171811984596866862289067278996923503838667554791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082E2LogH2 = N3.frac (3433326294271400641656434145029046628239980106765209729842846388189798362208) (16803423832864651490120397990098338332072787802440316916224687658424460441665) := rfl
  have hInt19 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16803423832864651490120397990098338332072787802440316916224687658424460441665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11832416856777451790831495374479281718780960039801770390603994865622287429689092998974501279555851597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104092963971129294185025 : Int) * (3433326294271400641656434145029046628239980106765209729842846388189798362208 : Int) * (11832416856777451790831495374479281718780960039801770390603994865622287429689092998974501279555851597 : Int) = (71477022050144751962558441058194194028138478726803744428563294571794278414431883354445752623907040 : Int) * 3520835091249453621830209 * 16803423832864651490120397990098338332072787802440316916224687658424460441665 := rfl
  have hBridge23 : ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH2) = N3.frac (71477022050144751962558441058194194028138478726803744428563294571794278414431883354445752623907040) (11832416856777451790831495374479281718780960039801770390603994865622287429689092998974501279555851597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11832416856777451790831495374479281718780960039801770390603994865622287429689092998974501279555851597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35497250570332355372494486123437845156342880119405311171811984596866862289067278996923503838667554791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11832416856777451790831495374479281718780960039801770390603994865622287429689092998974501279555851597 + (71477022050144751962558441058194194028138478726803744428563294571794278414431883354445752623907040 : Int) * 3) * (35497250570332355372494486123437845156342880119405311171811984596866862289067278996923503838667554791 : Int) = (12046847922927886046719170697653864300865375475982181623889684749337670264932388649037838537427572717 : Int) * 3 * 11832416856777451790831495374479281718780960039801770390603994865622287429689092998974501279555851597 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH2)) = N3.frac (12046847922927886046719170697653864300865375475982181623889684749337670264932388649037838537427572717) (35497250570332355372494486123437845156342880119405311171811984596866862289067278996923503838667554791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35497250570332355372494486123437845156342880119405311171811984596866862289067278996923503838667554791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35497250570332355372494486123437845156342880119405311171811984596866862289067278996923503838667554791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12046847922927886046719170697653864300865375475982181623889684749337670264932388649037838537427572717 : Int) * 35497250570332355372494486123437845156342880119405311171811984596866862289067278996923503838667554791 = (12046847922927886046719170697653864300865375475982181623889684749337670264932388649037838537427572717 : Int) * 35497250570332355372494486123437845156342880119405311171811984596866862289067278996923503838667554791 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH2)) = q11EdgeS001G038082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082E2LogY ^ 2) 1 4 q11EdgeS001G038082E2LogH2 q11EdgeS001G038082E2LogH1 q11EdgeS001G038082E2LogH2_exact hBridge32
theorem q11EdgeS001G038082E2LogH0_exact : hsum (q11EdgeS001G038082E2LogY ^ 2) 0 6 = q11EdgeS001G038082E2LogH0 := by
  have hBridge1 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt2 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge6 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge8 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082E2LogH0 = N3.frac (42077985852569281420807156133503089942164930491918621571994911262539263566265678822410892463372423227524868450802869548814748) (41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082E2LogH1 = N3.frac (12046847922927886046719170697653864300865375475982181623889684749337670264932388649037838537427572717) (35497250570332355372494486123437845156342880119405311171811984596866862289067278996923503838667554791) := rfl
  have hInt19 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35497250570332355372494486123437845156342880119405311171811984596866862289067278996923503838667554791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104092963971129294185025 : Int) * (12046847922927886046719170697653864300865375475982181623889684749337670264932388649037838537427572717 : Int) * (41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 : Int) = (417997368935668738158882444408046418383099883535707512579311655041945541620284980626900566573089189978915938393802813320975 : Int) * 3520835091249453621830209 * 35497250570332355372494486123437845156342880119405311171811984596866862289067278996923503838667554791 := rfl
  have hBridge23 : ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH1) = N3.frac (417997368935668738158882444408046418383099883535707512579311655041945541620284980626900566573089189978915938393802813320975) (41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 + (417997368935668738158882444408046418383099883535707512579311655041945541620284980626900566573089189978915938393802813320975 : Int) * 1) * (41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 : Int) = (42077985852569281420807156133503089942164930491918621571994911262539263566265678822410892463372423227524868450802869548814748 : Int) * 1 * 41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH1)) = N3.frac (42077985852569281420807156133503089942164930491918621571994911262539263566265678822410892463372423227524868450802869548814748) (41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42077985852569281420807156133503089942164930491918621571994911262539263566265678822410892463372423227524868450802869548814748 : Int) * 41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 = (42077985852569281420807156133503089942164930491918621571994911262539263566265678822410892463372423227524868450802869548814748 : Int) * 41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082E2LogY ^ 2) * q11EdgeS001G038082E2LogH1)) = q11EdgeS001G038082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082E2LogY ^ 2) 0 5 q11EdgeS001G038082E2LogH1 q11EdgeS001G038082E2LogH0 q11EdgeS001G038082E2LogH1_exact hBridge32
theorem q11EdgeS001G038082E2LogP0_exact : (q11EdgeS001G038082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082E2LogP0 := by
  have hBridge1 : q11EdgeS001G038082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082E2LogP1_exact : (q11EdgeS001G038082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082E2LogP1 := by
  have hBridge1 : q11EdgeS001G038082E2LogP1 = N3.frac (104092963971129294185025) (3520835091249453621830209) := rfl
  have hBridge2 : q11EdgeS001G038082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt4 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge8 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge10 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (104092963971129294185025 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1 * 3520835091249453621830209 := rfl
  have hBridge15 : (q11EdgeS001G038082E2LogP0 * (q11EdgeS001G038082E2LogY ^ 2)) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104092963971129294185025 : Int) * 3520835091249453621830209 = (104092963971129294185025 : Int) * 3520835091249453621830209 := rfl
  have hBridge19 : (q11EdgeS001G038082E2LogP0 * (q11EdgeS001G038082E2LogY ^ 2)) = q11EdgeS001G038082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E2LogY ^ 2) 0 q11EdgeS001G038082E2LogP0 q11EdgeS001G038082E2LogP1 q11EdgeS001G038082E2LogP0_exact hBridge19
theorem q11EdgeS001G038082E2LogP2_exact : (q11EdgeS001G038082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082E2LogP2 := by
  have hBridge1 : q11EdgeS001G038082E2LogP2 = N3.frac (10835345148294821318727950982454831278934250625) (12396279739773548411695914091572246924162824983681) := rfl
  have hBridge2 : q11EdgeS001G038082E2LogP1 = N3.frac (104092963971129294185025) (3520835091249453621830209) := rfl
  have hBridge3 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt4 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge8 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge10 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge9.trans hBridge8
  have hInt11 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12396279739773548411695914091572246924162824983681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104092963971129294185025 : Int) * (104092963971129294185025 : Int) * (12396279739773548411695914091572246924162824983681 : Int) = (10835345148294821318727950982454831278934250625 : Int) * 3520835091249453621830209 * 3520835091249453621830209 := rfl
  have hBridge15 : (q11EdgeS001G038082E2LogP1 * (q11EdgeS001G038082E2LogY ^ 2)) = N3.frac (10835345148294821318727950982454831278934250625) (12396279739773548411695914091572246924162824983681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12396279739773548411695914091572246924162824983681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12396279739773548411695914091572246924162824983681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10835345148294821318727950982454831278934250625 : Int) * 12396279739773548411695914091572246924162824983681 = (10835345148294821318727950982454831278934250625 : Int) * 12396279739773548411695914091572246924162824983681 := rfl
  have hBridge19 : (q11EdgeS001G038082E2LogP1 * (q11EdgeS001G038082E2LogY ^ 2)) = q11EdgeS001G038082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E2LogY ^ 2) 1 q11EdgeS001G038082E2LogP1 q11EdgeS001G038082E2LogP2 q11EdgeS001G038082E2LogP1_exact hBridge19
theorem q11EdgeS001G038082E2LogP3_exact : (q11EdgeS001G038082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082E2LogP3 := by
  have hBridge1 : q11EdgeS001G038082E2LogP3 = N3.frac (1127883192136203434736644675858157731644951447070092914260118471890625) (43645256708739354519793241532722956706682565720624199782401786125777819329) := rfl
  have hBridge2 : q11EdgeS001G038082E2LogP2 = N3.frac (10835345148294821318727950982454831278934250625) (12396279739773548411695914091572246924162824983681) := rfl
  have hBridge3 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt4 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge8 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge10 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge9.trans hBridge8
  have hInt11 : (12396279739773548411695914091572246924162824983681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43645256708739354519793241532722956706682565720624199782401786125777819329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10835345148294821318727950982454831278934250625 : Int) * (104092963971129294185025 : Int) * (43645256708739354519793241532722956706682565720624199782401786125777819329 : Int) = (1127883192136203434736644675858157731644951447070092914260118471890625 : Int) * 12396279739773548411695914091572246924162824983681 * 3520835091249453621830209 := rfl
  have hBridge15 : (q11EdgeS001G038082E2LogP2 * (q11EdgeS001G038082E2LogY ^ 2)) = N3.frac (1127883192136203434736644675858157731644951447070092914260118471890625) (43645256708739354519793241532722956706682565720624199782401786125777819329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43645256708739354519793241532722956706682565720624199782401786125777819329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43645256708739354519793241532722956706682565720624199782401786125777819329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1127883192136203434736644675858157731644951447070092914260118471890625 : Int) * 43645256708739354519793241532722956706682565720624199782401786125777819329 = (1127883192136203434736644675858157731644951447070092914260118471890625 : Int) * 43645256708739354519793241532722956706682565720624199782401786125777819329 := rfl
  have hBridge19 : (q11EdgeS001G038082E2LogP2 * (q11EdgeS001G038082E2LogY ^ 2)) = q11EdgeS001G038082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E2LogY ^ 2) 2 q11EdgeS001G038082E2LogP2 q11EdgeS001G038082E2LogP3 q11EdgeS001G038082E2LogP2_exact hBridge19
theorem q11EdgeS001G038082E2LogP4_exact : (q11EdgeS001G038082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082E2LogP4 := by
  have hBridge1 : q11EdgeS001G038082E2LogP4 = N3.frac (117404704482676123394898650029424066515421103340322431885705526304102693596354921730312890625) (153667751386720153127681758110120541802350130387035979098753180073016719866092116869798717916309761) := rfl
  have hBridge2 : q11EdgeS001G038082E2LogP3 = N3.frac (1127883192136203434736644675858157731644951447070092914260118471890625) (43645256708739354519793241532722956706682565720624199782401786125777819329) := rfl
  have hBridge3 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt4 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge8 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge10 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge9.trans hBridge8
  have hInt11 : (43645256708739354519793241532722956706682565720624199782401786125777819329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (153667751386720153127681758110120541802350130387035979098753180073016719866092116869798717916309761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1127883192136203434736644675858157731644951447070092914260118471890625 : Int) * (104092963971129294185025 : Int) * (153667751386720153127681758110120541802350130387035979098753180073016719866092116869798717916309761 : Int) = (117404704482676123394898650029424066515421103340322431885705526304102693596354921730312890625 : Int) * 43645256708739354519793241532722956706682565720624199782401786125777819329 * 3520835091249453621830209 := rfl
  have hBridge15 : (q11EdgeS001G038082E2LogP3 * (q11EdgeS001G038082E2LogY ^ 2)) = N3.frac (117404704482676123394898650029424066515421103340322431885705526304102693596354921730312890625) (153667751386720153127681758110120541802350130387035979098753180073016719866092116869798717916309761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (153667751386720153127681758110120541802350130387035979098753180073016719866092116869798717916309761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (153667751386720153127681758110120541802350130387035979098753180073016719866092116869798717916309761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117404704482676123394898650029424066515421103340322431885705526304102693596354921730312890625 : Int) * 153667751386720153127681758110120541802350130387035979098753180073016719866092116869798717916309761 = (117404704482676123394898650029424066515421103340322431885705526304102693596354921730312890625 : Int) * 153667751386720153127681758110120541802350130387035979098753180073016719866092116869798717916309761 := rfl
  have hBridge19 : (q11EdgeS001G038082E2LogP3 * (q11EdgeS001G038082E2LogY ^ 2)) = q11EdgeS001G038082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E2LogY ^ 2) 3 q11EdgeS001G038082E2LogP3 q11EdgeS001G038082E2LogP4 q11EdgeS001G038082E2LogP3_exact hBridge19
theorem q11EdgeS001G038082E2LogP5_exact : (q11EdgeS001G038082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082E2LogP5 := by
  have hBridge1 : q11EdgeS001G038082E2LogP5 = N3.frac (12221003673756287651791323956314747202868063502847483416952920233539942843980052942684432698300757139906611337890625) (541038811475761203670756801157078487321841955953024857914488306590874260060329790153038855802588753734363019641676191370049) := rfl
  have hBridge2 : q11EdgeS001G038082E2LogP4 = N3.frac (117404704482676123394898650029424066515421103340322431885705526304102693596354921730312890625) (153667751386720153127681758110120541802350130387035979098753180073016719866092116869798717916309761) := rfl
  have hBridge3 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt4 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge8 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge10 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge9.trans hBridge8
  have hInt11 : (153667751386720153127681758110120541802350130387035979098753180073016719866092116869798717916309761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (541038811475761203670756801157078487321841955953024857914488306590874260060329790153038855802588753734363019641676191370049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117404704482676123394898650029424066515421103340322431885705526304102693596354921730312890625 : Int) * (104092963971129294185025 : Int) * (541038811475761203670756801157078487321841955953024857914488306590874260060329790153038855802588753734363019641676191370049 : Int) = (12221003673756287651791323956314747202868063502847483416952920233539942843980052942684432698300757139906611337890625 : Int) * 153667751386720153127681758110120541802350130387035979098753180073016719866092116869798717916309761 * 3520835091249453621830209 := rfl
  have hBridge15 : (q11EdgeS001G038082E2LogP4 * (q11EdgeS001G038082E2LogY ^ 2)) = N3.frac (12221003673756287651791323956314747202868063502847483416952920233539942843980052942684432698300757139906611337890625) (541038811475761203670756801157078487321841955953024857914488306590874260060329790153038855802588753734363019641676191370049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (541038811475761203670756801157078487321841955953024857914488306590874260060329790153038855802588753734363019641676191370049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (541038811475761203670756801157078487321841955953024857914488306590874260060329790153038855802588753734363019641676191370049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12221003673756287651791323956314747202868063502847483416952920233539942843980052942684432698300757139906611337890625 : Int) * 541038811475761203670756801157078487321841955953024857914488306590874260060329790153038855802588753734363019641676191370049 = (12221003673756287651791323956314747202868063502847483416952920233539942843980052942684432698300757139906611337890625 : Int) * 541038811475761203670756801157078487321841955953024857914488306590874260060329790153038855802588753734363019641676191370049 := rfl
  have hBridge19 : (q11EdgeS001G038082E2LogP4 * (q11EdgeS001G038082E2LogY ^ 2)) = q11EdgeS001G038082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E2LogY ^ 2) 4 q11EdgeS001G038082E2LogP4 q11EdgeS001G038082E2LogP5 q11EdgeS001G038082E2LogP4_exact hBridge19
theorem q11EdgeS001G038082E2LogP6_exact : (q11EdgeS001G038082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082E2LogP6 := by
  have hBridge1 : q11EdgeS001G038082E2LogP6 = N3.frac (1272120495103351993482812328387467988736415836010426871842100908608377306338204304786320662559375762647801158396493610481213868261962890625) (1904908433171757632893738832664220350201245320850939309523803152273901105894650074457733536974515474276719473317061314662061922209903023158566010241) := rfl
  have hBridge2 : q11EdgeS001G038082E2LogP5 = N3.frac (12221003673756287651791323956314747202868063502847483416952920233539942843980052942684432698300757139906611337890625) (541038811475761203670756801157078487321841955953024857914488306590874260060329790153038855802588753734363019641676191370049) := rfl
  have hBridge3 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hInt4 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge8 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge10 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge9.trans hBridge8
  have hInt11 : (541038811475761203670756801157078487321841955953024857914488306590874260060329790153038855802588753734363019641676191370049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1904908433171757632893738832664220350201245320850939309523803152273901105894650074457733536974515474276719473317061314662061922209903023158566010241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12221003673756287651791323956314747202868063502847483416952920233539942843980052942684432698300757139906611337890625 : Int) * (104092963971129294185025 : Int) * (1904908433171757632893738832664220350201245320850939309523803152273901105894650074457733536974515474276719473317061314662061922209903023158566010241 : Int) = (1272120495103351993482812328387467988736415836010426871842100908608377306338204304786320662559375762647801158396493610481213868261962890625 : Int) * 541038811475761203670756801157078487321841955953024857914488306590874260060329790153038855802588753734363019641676191370049 * 3520835091249453621830209 := rfl
  have hBridge15 : (q11EdgeS001G038082E2LogP5 * (q11EdgeS001G038082E2LogY ^ 2)) = N3.frac (1272120495103351993482812328387467988736415836010426871842100908608377306338204304786320662559375762647801158396493610481213868261962890625) (1904908433171757632893738832664220350201245320850939309523803152273901105894650074457733536974515474276719473317061314662061922209903023158566010241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1904908433171757632893738832664220350201245320850939309523803152273901105894650074457733536974515474276719473317061314662061922209903023158566010241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1904908433171757632893738832664220350201245320850939309523803152273901105894650074457733536974515474276719473317061314662061922209903023158566010241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1272120495103351993482812328387467988736415836010426871842100908608377306338204304786320662559375762647801158396493610481213868261962890625 : Int) * 1904908433171757632893738832664220350201245320850939309523803152273901105894650074457733536974515474276719473317061314662061922209903023158566010241 = (1272120495103351993482812328387467988736415836010426871842100908608377306338204304786320662559375762647801158396493610481213868261962890625 : Int) * 1904908433171757632893738832664220350201245320850939309523803152273901105894650074457733536974515474276719473317061314662061922209903023158566010241 := rfl
  have hBridge19 : (q11EdgeS001G038082E2LogP5 * (q11EdgeS001G038082E2LogY ^ 2)) = q11EdgeS001G038082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E2LogY ^ 2) 5 q11EdgeS001G038082E2LogP5 q11EdgeS001G038082E2LogP6 q11EdgeS001G038082E2LogP5_exact hBridge19
def q11EdgeS001G038082E2LogPositive : QI := ⟨((-953075058773 : Rat) / 549755813888), ((-1906150117023 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082E2LogPositive_exact : logPos q11EdgeS001G038082E2LogArgument q11EdgeS001G038082E2LogK = q11EdgeS001G038082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082E2LogArgument q11EdgeS001G038082E2LogK q11EdgeS001G038082E2LogDown q11EdgeS001G038082E2LogUp q11EdgeS001G038082E2LogY q11EdgeS001G038082E2LogH0 q11EdgeS001G038082E2LogP6 q11EdgeS001G038082E2LogPositive
    q11EdgeS001G038082E2LogDown_exact q11EdgeS001G038082E2LogUp_exact q11EdgeS001G038082E2LogY_exact q11EdgeS001G038082E2LogH0_exact q11EdgeS001G038082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E2LogDown = N3.frac (776877215521) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082E2LogUp = N3.frac (388438607761) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082E2LogY = N3.frac (-322634412255) (1876388843297) := rfl
  have hBridge7 : q11EdgeS001G038082E2LogH0 = N3.frac (42077985852569281420807156133503089942164930491918621571994911262539263566265678822410892463372423227524868450802869548814748) (41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773) := rfl
  have hBridge8 : q11EdgeS001G038082E2LogP6 = N3.frac (1272120495103351993482812328387467988736415836010426871842100908608377306338204304786320662559375762647801158396493610481213868261962890625) (1904908433171757632893738832664220350201245320850939309523803152273901105894650074457733536974515474276719473317061314662061922209903023158566010241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (776877215521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 776877215520 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1876388843297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1876388843296 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-322634412255 : Int) * 1 < (0 : Int) * 1876388843297 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322634412254 rfl
  have hBridge16 : q11EdgeS001G038082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G038082E2LogY) = N3.frac (322634412255) (1876388843297) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-322634412255) (1876388843297))
  have hInt18 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-322634412255 : Int) * (42077985852569281420807156133503089942164930491918621571994911262539263566265678822410892463372423227524868450802869548814748 : Int) * (78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581 : Int) = (-13575806234417895192869808146830787737716784291533092498170342363040235299562662532047138812030170883187596071020976199749283252855936740 : Int) * 1876388843297 * 41659988483633612682648273689095043523781830608382914059415599607497318024645393841783991896799334037545952512409066735493773 := rfl
  have hBridge22 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogH0) = N3.frac (-13575806234417895192869808146830787737716784291533092498170342363040235299562662532047138812030170883187596071020976199749283252855936740) (78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13575806234417895192869808146830787737716784291533092498170342363040235299562662532047138812030170883187596071020976199749283252855936740 : Int) * (78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581 : Int) = (-27151612468835790385739616293661575475433568583066184996340684726080470599125325064094277624060341766375192142041952399498566505711873480 : Int) * 1 * 78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogH0)) = N3.frac (-27151612468835790385739616293661575475433568583066184996340684726080470599125325064094277624060341766375192142041952399498566505711873480) (78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1904908433171757632893738832664220350201245320850939309523803152273901105894650074457733536974515474276719473317061314662061922209903023158566010241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3574348931505854929713913367136427463712442968760427646753316852783547651411431561552321555959855671745121010233155735953972516664428327663045079373330246204577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (322634412255 : Int) * (1272120495103351993482812328387467988736415836010426871842100908608377306338204304786320662559375762647801158396493610481213868261962890625 : Int) * (3574348931505854929713913367136427463712442968760427646753316852783547651411431561552321555959855671745121010233155735953972516664428327663045079373330246204577 : Int) = (410429848255209575897709746013758786453600483366498537848434435813265282199706632126845450328806383221565709307360874270469344105653395589417724609375 : Int) * 1876388843297 * 1904908433171757632893738832664220350201245320850939309523803152273901105894650074457733536974515474276719473317061314662061922209903023158566010241 := rfl
  have hBridge32 : ((-q11EdgeS001G038082E2LogY) * q11EdgeS001G038082E2LogP6) = N3.frac (410429848255209575897709746013758786453600483366498537848434435813265282199706632126845450328806383221565709307360874270469344105653395589417724609375) (3574348931505854929713913367136427463712442968760427646753316852783547651411431561552321555959855671745121010233155735953972516664428327663045079373330246204577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1876388843297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-322634412255 : Int) * (-322634412255 : Int) * (3520835091249453621830209 : Int) = (104092963971129294185025 : Int) * 1876388843297 * 1876388843297 := rfl
  have hBridge37 : (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) = N3.frac (104092963971129294185025) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G038082E2LogY ^ 2) = (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogY) := pow_two q11EdgeS001G038082E2LogY
  have hBridge39 : (q11EdgeS001G038082E2LogY ^ 2) = N3.frac (104092963971129294185025) (3520835091249453621830209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3520835091249453621830209 - (104092963971129294185025 : Int) * 1) * (3520835091249453621830209 : Int) = (3416742127278324327645184 : Int) * 1 * 3520835091249453621830209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G038082E2LogY ^ 2)) = N3.frac (3416742127278324327645184) (3520835091249453621830209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3574348931505854929713913367136427463712442968760427646753316852783547651411431561552321555959855671745121010233155735953972516664428327663045079373330246204577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3520835091249453621830209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3468673838834744531518241189717241290659931670277008986249859023726019485508328938665950055383714765665119116405679350444687916911019913082206247583337521610752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3416742127278324327645184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (410429848255209575897709746013758786453600483366498537848434435813265282199706632126845450328806383221565709307360874270469344105653395589417724609375 : Int) * 3520835091249453621830209 * (3468673838834744531518241189717241290659931670277008986249859023726019485508328938665950055383714765665119116405679350444687916911019913082206247583337521610752 : Int) = (410429848255209575897709746013758786453600483366498537848434435813265282199706632126845450328806383221565709307360874270469344105653395589417724609375 : Int) * 3574348931505854929713913367136427463712442968760427646753316852783547651411431561552321555959855671745121010233155735953972516664428327663045079373330246204577 * (3416742127278324327645184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G038082E2LogY) * q11EdgeS001G038082E2LogP6) / ((1 : Rat) - (q11EdgeS001G038082E2LogY ^ 2))) = N3.frac (410429848255209575897709746013758786453600483366498537848434435813265282199706632126845450328806383221565709307360874270469344105653395589417724609375) (3468673838834744531518241189717241290659931670277008986249859023726019485508328938665950055383714765665119116405679350444687916911019913082206247583337521610752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3468673838834744531518241189717241290659931670277008986249859023726019485508328938665950055383714765665119116405679350444687916911019913082206247583337521610752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1734336919417372265759120594858620645329965835138504493124929511863009742754164469332975027691857382832559558202839675222343958455509956541103123791668760805376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (410429848255209575897709746013758786453600483366498537848434435813265282199706632126845450328806383221565709307360874270469344105653395589417724609375 : Int) * (1734336919417372265759120594858620645329965835138504493124929511863009742754164469332975027691857382832559558202839675222343958455509956541103123791668760805376 : Int) = (410429848255209575897709746013758786453600483366498537848434435813265282199706632126845450328806383221565709307360874270469344105653395589417724609375 : Int) * 1 * 3468673838834744531518241189717241290659931670277008986249859023726019485508328938665950055383714765665119116405679350444687916911019913082206247583337521610752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G038082E2LogY) * q11EdgeS001G038082E2LogP6) / ((1 : Rat) - (q11EdgeS001G038082E2LogY ^ 2)))) = N3.frac (410429848255209575897709746013758786453600483366498537848434435813265282199706632126845450328806383221565709307360874270469344105653395589417724609375) (1734336919417372265759120594858620645329965835138504493124929511863009742754164469332975027691857382832559558202839675222343958455509956541103123791668760805376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G038082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G038082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G038082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G038082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((388438607761 : Int) * 1099511627776 - (776877215521 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G038082E2LogUp - q11EdgeS001G038082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (776877215521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (776877215521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (776877215521 : Int) = (1 : Int) * 1099511627776 * (776877215521 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G038082E2LogUp - q11EdgeS001G038082E2LogDown) / q11EdgeS001G038082E2LogDown) = N3.frac (1) (776877215521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1734336919417372265759120594858620645329965835138504493124929511863009742754164469332975027691857382832559558202839675222343958455509956541103123791668760805376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27151612468835790385739616293661575475433568583066184996340684726080470599125325064094277624060341766375192142041952399498566505711873480 : Int) * 1734336919417372265759120594858620645329965835138504493124929511863009742754164469332975027691857382832559558202839675222343958455509956541103123791668760805376 - (410429848255209575897709746013758786453600483366498537848434435813265282199706632126845450328806383221565709307360874270469344105653395589417724609375 : Int) * 78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581) * (12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632 : Int) = (-4216820827682403207839623522878809480937609156378632293874804737479295211047448891794139092520044693829465915439697269211617603098040541480263493428258496780185 : Int) * 78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581 * 1734336919417372265759120594858620645329965835138504493124929511863009742754164469332975027691857382832559558202839675222343958455509956541103123791668760805376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082E2LogY) * q11EdgeS001G038082E2LogP6) / ((1 : Rat) - (q11EdgeS001G038082E2LogY ^ 2))))) = N3.frac (-4216820827682403207839623522878809480937609156378632293874804737479295211047448891794139092520044693829465915439697269211617603098040541480263493428258496780185) (12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G038082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5788974016152193956524774629597828158049469397530332303941014567871603107108665125527775380059719886697729543409289229658321241945538375753270085593071616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4216820827682403207839623522878809480937609156378632293874804737479295211047448891794139092520044693829465915439697269211617603098040541480263493428258496780185 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632) * (5788974016152193956524774629597828158049469397530332303941014567871603107108665125527775380059719886697729543409289229658321241945538375753270085593071616000000000000000000000 : Int) = (-10035958895385179679789902570846090403057415385766320355008614585577347962177996670116530272928479806597143031594652803833781251662913850747111565731569350738987993389011637101 : Int) * 12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082E2LogY) * q11EdgeS001G038082E2LogP6) / ((1 : Rat) - (q11EdgeS001G038082E2LogY ^ 2))))) + ((q11EdgeS001G038082E2LogK : Rat) * L2.hi)) = N3.frac (-10035958895385179679789902570846090403057415385766320355008614585577347962177996670116530272928479806597143031594652803833781251662913850747111565731569350738987993389011637101) (5788974016152193956524774629597828158049469397530332303941014567871603107108665125527775380059719886697729543409289229658321241945538375753270085593071616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1734336919417372265759120594858620645329965835138504493124929511863009742754164469332975027691857382832559558202839675222343958455509956541103123791668760805376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27151612468835790385739616293661575475433568583066184996340684726080470599125325064094277624060341766375192142041952399498566505711873480 : Int) * 1734336919417372265759120594858620645329965835138504493124929511863009742754164469332975027691857382832559558202839675222343958455509956541103123791668760805376 + (410429848255209575897709746013758786453600483366498537848434435813265282199706632126845450328806383221565709307360874270469344105653395589417724609375 : Int) * 78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581) * (12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632 : Int) = (-4216820821936385332266689460310873036744986146028225526743825207601213109661734940998246242744208389226176550337777338908565363311469724001115955176410352248935 : Int) * 78170337602571615517143703410174927720284860046248805903604995679309579777294119489384071582166523391230770603243339770708440573616289581 * 1734336919417372265759120594858620645329965835138504493124929511863009742754164469332975027691857382832559558202839675222343958455509956541103123791668760805376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082E2LogY) * q11EdgeS001G038082E2LogP6) / ((1 : Rat) - (q11EdgeS001G038082E2LogY ^ 2))))) = N3.frac (-4216820821936385332266689460310873036744986146028225526743825207601213109661734940998246242744208389226176550337777338908565363311469724001115955176410352248935) (12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (776877215521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4216820821936385332266689460310873036744986146028225526743825207601213109661734940998246242744208389226176550337777338908565363311469724001115955176410352248935 : Int) * 776877215521 + (1 : Int) * 12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632) * (12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632 : Int) = (-4216820821920758205877379827885260547041235164759383062874032594651800562871574373190107481128847420772184837998397898132196102588502037437516062500767679703143 : Int) * 12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632 * 776877215521 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082E2LogY) * q11EdgeS001G038082E2LogP6) / ((1 : Rat) - (q11EdgeS001G038082E2LogY ^ 2))))) + ((q11EdgeS001G038082E2LogUp - q11EdgeS001G038082E2LogDown) / q11EdgeS001G038082E2LogDown)) = N3.frac (-4216820821920758205877379827885260547041235164759383062874032594651800562871574373190107481128847420772184837998397898132196102588502037437516062500767679703143) (12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G038082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5788974016152193956524774629597828158049469397530332303941014567871603107108665125527775380059719886697729543409289229658321241945538375753270085593071616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4216820821920758205877379827885260547041235164759383062874032594651800562871574373190107481128847420772184837998397898132196102588502037437516062500767679703143 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632) * (5788974016152193956524774629597828158049469397530332303941014567871603107108665125527775380059719886697729543409289229658321241945538375753270085593071616000000000000000000000 : Int) = (-10035958892637813250467409774966062562625724368640585110240761962343822823761885900954297994204879621380266654570486041272423117238523887837479719138729176794220306672415337619 : Int) * 12140358435921605860313844164010344517309760845969531451874506583041068199279151285330825193843001679827916907419877726556407709188569695787721866541681325637632 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082E2LogY) * q11EdgeS001G038082E2LogP6) / ((1 : Rat) - (q11EdgeS001G038082E2LogY ^ 2))))) + ((q11EdgeS001G038082E2LogUp - q11EdgeS001G038082E2LogDown) / q11EdgeS001G038082E2LogDown)) + ((q11EdgeS001G038082E2LogK : Rat) * L2.lo)) = N3.frac (-10035958892637813250467409774966062562625724368640585110240761962343822823761885900954297994204879621380266654570486041272423117238523887837479719138729176794220306672415337619) (5788974016152193956524774629597828158049469397530332303941014567871603107108665125527775380059719886697729543409289229658321241945538375753270085593071616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5788974016152193956524774629597828158049469397530332303941014567871603107108665125527775380059719886697729543409289229658321241945538375753270085593071616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1906150117546 : Int) * 5788974016152193956524774629597828158049469397530332303941014567871603107108665125527775380059719886697729543409289229658321241945538375753270085593071616000000000000000000000 ≤ (-10035958895385179679789902570846090403057415385766320355008614585577347962177996670116530272928479806597143031594652803833781251662913850747111565731569350738987993389011637101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1258408623455748509626733540994040194058848564201900108189147003155256209385989995945507947940572801201473340677587398515565786136738579325104859540017217927888099272896282624 rfl
  have hInt115 : (-10035958895385179679789902570846090403057415385766320355008614585577347962177996670116530272928479806597143031594652803833781251662913850747111565731569350738987993389011637101 : Int) * 1099511627776 < ((-1906150117546 : Int)+1) * 5788974016152193956524774629597828158049469397530332303941014567871603107108665125527775380059719886697729543409289229658321241945538375753270085593071616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4530565392696445446898041088603787963990620833328432195751867564716346897722675129582267432119147085496256202731701831142755455808799796428165226053054398072111900727103717375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082E2LogY) * q11EdgeS001G038082E2LogP6) / ((1 : Rat) - (q11EdgeS001G038082E2LogY ^ 2))))) + ((q11EdgeS001G038082E2LogK : Rat) * L2.hi))) = N3.frac (-1906150117546) 1099511627776 := root129_rdn_cert (-1906150117546 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5788974016152193956524774629597828158049469397530332303941014567871603107108665125527775380059719886697729543409289229658321241945538375753270085593071616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1906150117023 : Int)-1) * 5788974016152193956524774629597828158049469397530332303941014567871603107108665125527775380059719886697729543409289229658321241945538375753270085593071616000000000000000000000 < (-10035958892637813250467409774966062562625724368640585110240761962343822823761885900954297994204879621380266654570486041272423117238523887837479719138729176794220306672415337619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175306993521414051777094132174318468430074888883862458544404088692096523352191071642130791589628832989735674943586975131506405131283272300539340975136005858698136984701894655 rfl
  have hInt119 : (-10035958892637813250467409774966062562625724368640585110240761962343822823761885900954297994204879621380266654570486041272423117238523887837479719138729176794220306672415337619 : Int) * 1099511627776 ≤ (-1906150117023 : Int) * 5788974016152193956524774629597828158049469397530332303941014567871603107108665125527775380059719886697729543409289229658321241945538375753270085593071616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5613667022630779904747680497423509689619394508646469845396610479179506583756474053885644588470091053707993868465702254526814836814255103452730744617935610141301863015298105344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082E2LogY) * q11EdgeS001G038082E2LogP6) / ((1 : Rat) - (q11EdgeS001G038082E2LogY ^ 2))))) + ((q11EdgeS001G038082E2LogUp - q11EdgeS001G038082E2LogDown) / q11EdgeS001G038082E2LogDown)) + ((q11EdgeS001G038082E2LogK : Rat) * L2.lo))) = N3.frac (-1906150117023) 1099511627776 := root129_rup_cert (-1906150117023 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G038082E2LogPositive.lo = N3.frac (-953075058773) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G038082E2LogPositive.hi = N3.frac (-1906150117023) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1906150117546 : Int) * 549755813888 = (-953075058773 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082E2LogY) * q11EdgeS001G038082E2LogP6) / ((1 : Rat) - (q11EdgeS001G038082E2LogY ^ 2))))) + ((q11EdgeS001G038082E2LogK : Rat) * L2.hi))) = q11EdgeS001G038082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1906150117023 : Int) * 1099511627776 = (-1906150117023 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G038082E2LogY * q11EdgeS001G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082E2LogY) * q11EdgeS001G038082E2LogP6) / ((1 : Rat) - (q11EdgeS001G038082E2LogY ^ 2))))) + ((q11EdgeS001G038082E2LogUp - q11EdgeS001G038082E2LogDown) / q11EdgeS001G038082E2LogDown)) + ((q11EdgeS001G038082E2LogK : Rat) * L2.lo))) = q11EdgeS001G038082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G038082E2LogValue : QI := ⟨((-953075058773 : Rat) / 549755813888), ((-1906150117023 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082E2LogValue_exact : logI q11EdgeS001G038082E2LogArgument = q11EdgeS001G038082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082E2LogArgument q11EdgeS001G038082E2LogK q11EdgeS001G038082E2LogPositive q11EdgeS001G038082E2LogValue q11EdgeS001G038082E2LogK_exact q11EdgeS001G038082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E2LogArgument = N3.frac (278011789220592820428952766242236069670481) (1573876482921484851173882678244162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt7 : (0 : Int) * 1573876482921484851173882678244162025000000 < (278011789220592820428952766242236069670481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278011789220592820428952766242236069670480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082E2LogPositive.lo = N3.frac (-953075058773) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G038082E2LogPositive.hi = N3.frac (-1906150117023) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G038082E2LogValue.lo = N3.frac (-953075058773) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G038082E2LogValue.hi = N3.frac (-1906150117023) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-953075058773 : Int) * 549755813888 = (-953075058773 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G038082E2LogPositive.lo = q11EdgeS001G038082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1906150117023 : Int) * 1099511627776 = (-1906150117023 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G038082E2LogPositive.hi = q11EdgeS001G038082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082E2AtanMagnitude : Rat := ((498233060473032818441 : Rat) / 172556097175000000000)
def q11EdgeS001G038082E2AtanReduced : Rat := ((172556097175000000000 : Rat) / 498233060473032818441)
def q11EdgeS001G038082E2AtanRatio : Rat := ((191991328226967181559 : Rat) / 2165488339067131273764)
def q11EdgeS001G038082E2AtanDown : Rat := ((6092641265 : Rat) / 68719476736)
def q11EdgeS001G038082E2AtanUp : Rat := ((97482260241 : Rat) / 1099511627776)
def q11EdgeS001G038082E2AtanIndex : Nat := 1
theorem q11EdgeS001G038082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082E2AtanArgument = q11EdgeS001G038082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082E2AtanArgument = N3.frac (498233060473032818441) (172556097175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (0 : Int) * 172556097175000000000 ≤ (498233060473032818441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498233060473032818441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082E2AtanMagnitude = N3.frac (498233060473032818441) (172556097175000000000) := rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (498233060473032818441 : Int) * 172556097175000000000 = (498233060473032818441 : Int) * 172556097175000000000 := rfl
  have hBridge11 : q11EdgeS001G038082E2AtanArgument = q11EdgeS001G038082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082E2AtanMagnitude = q11EdgeS001G038082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G038082E2AtanMagnitude = N3.frac (498233060473032818441) (172556097175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (1 : Int) * 172556097175000000000 < (498233060473032818441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325676963298032818440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (498233060473032818441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (498233060473032818441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 172556097175000000000 * (498233060473032818441 : Int) = (172556097175000000000 : Int) * 1 * (498233060473032818441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082E2AtanMagnitude) = N3.frac (172556097175000000000) (498233060473032818441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082E2AtanReduced = N3.frac (172556097175000000000) (498233060473032818441) := rfl
  have hInt14 : (498233060473032818441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (498233060473032818441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (172556097175000000000 : Int) * 498233060473032818441 = (172556097175000000000 : Int) * 498233060473032818441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082E2AtanMagnitude) = q11EdgeS001G038082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082E2AtanIndex_exact : atIdx q11EdgeS001G038082E2AtanReduced = q11EdgeS001G038082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G038082E2AtanReduced = N3.frac (172556097175000000000) (498233060473032818441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (498233060473032818441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498233060473032818440 rfl
  have hInt12 : (1 : Int) * 498233060473032818441 ≤ (172556097175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 882215716926967181559 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G038082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (498233060473032818441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498233060473032818440 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (172556097175000000000 : Int) * 8 < (3 : Int) * 498233060473032818441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114250404019098455322 rfl
  have hBridge25 : q11EdgeS001G038082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G038082E2AtanIndex]
theorem q11EdgeS001G038082E2AtanRatio_exact : (q11EdgeS001G038082E2AtanReduced - (q11EdgeS001G038082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082E2AtanReduced * ((q11EdgeS001G038082E2AtanIndex : Rat) / 4)) = q11EdgeS001G038082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G038082E2AtanReduced = N3.frac (172556097175000000000) (498233060473032818441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G038082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G038082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G038082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (498233060473032818441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1992932241892131273764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((172556097175000000000 : Int) * 4 - (1 : Int) * 498233060473032818441) * (1992932241892131273764 : Int) = (191991328226967181559 : Int) * 498233060473032818441 * 4 := rfl
  have hBridge16 : (q11EdgeS001G038082E2AtanReduced - ((q11EdgeS001G038082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (191991328226967181559) (1992932241892131273764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (498233060473032818441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (498233060473032818441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172556097175000000000 : Int) * (1 : Int) * (498233060473032818441 : Int) = (43139024293750000000 : Int) * 498233060473032818441 * 4 := rfl
  have hBridge22 : (q11EdgeS001G038082E2AtanReduced * ((q11EdgeS001G038082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (43139024293750000000) (498233060473032818441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (498233060473032818441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (498233060473032818441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 498233060473032818441 + (43139024293750000000 : Int) * 1) * (498233060473032818441 : Int) = (541372084766782818441 : Int) * 1 * 498233060473032818441 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082E2AtanReduced * ((q11EdgeS001G038082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (541372084766782818441) (498233060473032818441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1992932241892131273764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (498233060473032818441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2165488339067131273764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (541372084766782818441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (191991328226967181559 : Int) * 498233060473032818441 * (2165488339067131273764 : Int) = (191991328226967181559 : Int) * 1992932241892131273764 * (541372084766782818441 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082E2AtanReduced - ((q11EdgeS001G038082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082E2AtanReduced * ((q11EdgeS001G038082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (191991328226967181559) (2165488339067131273764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082E2AtanRatio = N3.frac (191991328226967181559) (2165488339067131273764) := rfl
  have hInt35 : (2165488339067131273764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2165488339067131273764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (191991328226967181559 : Int) * 2165488339067131273764 = (191991328226967181559 : Int) * 2165488339067131273764 := rfl
  have hBridge38 : ((q11EdgeS001G038082E2AtanReduced - ((q11EdgeS001G038082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082E2AtanReduced * ((q11EdgeS001G038082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082E2AtanDown_exact : rdn q11EdgeS001G038082E2AtanRatio = q11EdgeS001G038082E2AtanDown := by
  have hBridge1 : q11EdgeS001G038082E2AtanRatio = N3.frac (191991328226967181559) (2165488339067131273764) := rfl
  have hInt2 : 0 < (2165488339067131273764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97482260240 : Int) * 2165488339067131273764 ≤ (191991328226967181559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2081532116362087039424 rfl
  have hInt4 : (191991328226967181559 : Int) * 1099511627776 < ((97482260240 : Int)+1) * 2165488339067131273764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83956222705044234339 rfl
  have hBridge5 : (rdn q11EdgeS001G038082E2AtanRatio) = N3.frac (97482260240) 1099511627776 := root129_rdn_cert (97482260240 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97482260240 : Int) * 68719476736 = (6092641265 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082E2AtanRatio) = q11EdgeS001G038082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082E2AtanUp_exact : rup q11EdgeS001G038082E2AtanRatio = q11EdgeS001G038082E2AtanUp := by
  have hBridge1 : q11EdgeS001G038082E2AtanRatio = N3.frac (191991328226967181559) (2165488339067131273764) := rfl
  have hInt2 : 0 < (2165488339067131273764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97482260241 : Int)-1) * 2165488339067131273764 < (191991328226967181559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2081532116362087039423 rfl
  have hInt4 : (191991328226967181559 : Int) * 1099511627776 ≤ (97482260241 : Int) * 2165488339067131273764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83956222705044234340 rfl
  have hBridge5 : (rup q11EdgeS001G038082E2AtanRatio) = N3.frac (97482260241) 1099511627776 := root129_rup_cert (97482260241 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082E2AtanUp = N3.frac (97482260241) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97482260241 : Int) * 1099511627776 = (97482260241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082E2AtanRatio) = q11EdgeS001G038082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082E2AtanH0 : Rat := ((1623295570670955901796978928962253077501579537280737445571031116312241759700888101048093616150131991301182479393 : Rat) / (693 * 2 ^ 360))
def q11EdgeS001G038082E2AtanH1 : Rat := ((114342873156266656216192870601159557434429542356680493448007406333844440896018641701545151 : Rat) / (693 * 2 ^ 288))
def q11EdgeS001G038082E2AtanH2 : Rat := ((72574141340281094156774105205862811347044620801693332168407808153573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS001G038082E2AtanH3 : Rat := ((2194362825588329691223821316908419561614367359 : Rat) / (693 * 2 ^ 144))
def q11EdgeS001G038082E2AtanH4 : Rat := ((51611948813310270148631 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G038082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082E2AtanP1 : Rat := ((37120277583980800225 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G038082E2AtanP2 : Rat := ((1377915007911787475100899681431360050625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G038082E2AtanP3 : Rat := ((51148587580818651603238855043499500145667238899084011390625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G038082E2AtanP4 : Rat := ((1898649769028541340103693420242454264884323537213431787944484194525202562890625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G038082E2AtanP5 : Rat := ((70478406461100486914899301140726077503593117784093772408806976065169790409302277310213076650390625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G038082E2AtanP6 : Rat := ((2616178011512676002852210168150203333511315105512866262147632178805596392125519864205798521817825225757504746337890625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G038082E2AtanH6_exact : hsum (-q11EdgeS001G038082E2AtanDown ^ 2) 6 0 = q11EdgeS001G038082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge8 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (-37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082E2AtanH5_exact : hsum (-q11EdgeS001G038082E2AtanDown ^ 2) 5 1 = q11EdgeS001G038082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge8 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (-37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-37120277583980800225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH6)) = q11EdgeS001G038082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082E2AtanDown ^ 2) 5 0 q11EdgeS001G038082E2AtanH6 q11EdgeS001G038082E2AtanH5 q11EdgeS001G038082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_36e0d5326790d06f : q11EdgeS001G038082E2AtanH4 = N3.frac (51611948813310270148631) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanH4_exact : hsum (-q11EdgeS001G038082E2AtanDown ^ 2) 4 2 = q11EdgeS001G038082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge8 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (-37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E2AtanH4 = N3.frac (51611948813310270148631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_36e0d5326790d06f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-37120277583980800225 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-37120277583980800225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH5) = N3.frac (-37120277583980800225) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-37120277583980800225 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51611948813310270148631 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH5)) = N3.frac (51611948813310270148631) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51611948813310270148631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51611948813310270148631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH5)) = q11EdgeS001G038082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082E2AtanDown ^ 2) 4 1 q11EdgeS001G038082E2AtanH5 q11EdgeS001G038082E2AtanH4 q11EdgeS001G038082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b641fdd8594bb324 : q11EdgeS001G038082E2AtanH3 = N3.frac (2194362825588329691223821316908419561614367359) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanH3_exact : hsum (-q11EdgeS001G038082E2AtanDown ^ 2) 3 3 = q11EdgeS001G038082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge8 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (-37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E2AtanH3 = N3.frac (2194362825588329691223821316908419561614367359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b641fdd8594bb324
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082E2AtanH4 = N3.frac (51611948813310270148631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_36e0d5326790d06f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-37120277583980800225 : Int) * (51611948813310270148631 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-1915849866600285684030684583395461068241975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH4) = N3.frac (-1915849866600285684030684583395461068241975) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-1915849866600285684030684583395461068241975 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2194362825588329691223821316908419561614367359 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH4)) = N3.frac (2194362825588329691223821316908419561614367359) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2194362825588329691223821316908419561614367359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2194362825588329691223821316908419561614367359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH4)) = q11EdgeS001G038082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082E2AtanDown ^ 2) 3 2 q11EdgeS001G038082E2AtanH4 q11EdgeS001G038082E2AtanH3 q11EdgeS001G038082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4df0ae7d54817400 : q11EdgeS001G038082E2AtanH2 = N3.frac (72574141340281094156774105205862811347044620801693332168407808153573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanH2_exact : hsum (-q11EdgeS001G038082E2AtanDown ^ 2) 2 4 = q11EdgeS001G038082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge8 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (-37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E2AtanH2 = N3.frac (72574141340281094156774105205862811347044620801693332168407808153573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_4df0ae7d54817400
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082E2AtanH3 = N3.frac (2194362825588329691223821316908419561614367359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b641fdd8594bb324
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-37120277583980800225 : Int) * (2194362825588329691223821316908419561614367359 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-81455357205807244976617595784159649989936062177440386165939855775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH3) = N3.frac (-81455357205807244976617595784159649989936062177440386165939855775) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-81455357205807244976617595784159649989936062177440386165939855775 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72574141340281094156774105205862811347044620801693332168407808153573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH3)) = N3.frac (72574141340281094156774105205862811347044620801693332168407808153573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72574141340281094156774105205862811347044620801693332168407808153573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72574141340281094156774105205862811347044620801693332168407808153573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH3)) = q11EdgeS001G038082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082E2AtanDown ^ 2) 2 3 q11EdgeS001G038082E2AtanH3 q11EdgeS001G038082E2AtanH2 q11EdgeS001G038082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7d5513e501fb3beb : q11EdgeS001G038082E2AtanH1 = N3.frac (114342873156266656216192870601159557434429542356680493448007406333844440896018641701545151) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanH1_exact : hsum (-q11EdgeS001G038082E2AtanDown ^ 2) 1 5 = q11EdgeS001G038082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge8 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (-37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E2AtanH1 = N3.frac (114342873156266656216192870601159557434429542356680493448007406333844440896018641701545151) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_7d5513e501fb3beb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082E2AtanH2 = N3.frac (72574141340281094156774105205862811347044620801693332168407808153573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_4df0ae7d54817400
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-37120277583980800225 : Int) * (72574141340281094156774105205862811347044620801693332168407808153573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-538794454394058121700428720756056628775828477506829280739772328475402913876568046590785 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH2) = N3.frac (-538794454394058121700428720756056628775828477506829280739772328475402913876568046590785) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-538794454394058121700428720756056628775828477506829280739772328475402913876568046590785 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114342873156266656216192870601159557434429542356680493448007406333844440896018641701545151 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH2)) = N3.frac (114342873156266656216192870601159557434429542356680493448007406333844440896018641701545151) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114342873156266656216192870601159557434429542356680493448007406333844440896018641701545151 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114342873156266656216192870601159557434429542356680493448007406333844440896018641701545151 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH2)) = q11EdgeS001G038082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082E2AtanDown ^ 2) 1 4 q11EdgeS001G038082E2AtanH2 q11EdgeS001G038082E2AtanH1 q11EdgeS001G038082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c08fc92a28eac964 : q11EdgeS001G038082E2AtanH0 = N3.frac (1623295570670955901796978928962253077501579537280737445571031116312241759700888101048093616150131991301182479393) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanH0_exact : hsum (-q11EdgeS001G038082E2AtanDown ^ 2) 0 6 = q11EdgeS001G038082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge8 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (-37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082E2AtanH0 = N3.frac (1623295570670955901796978928962253077501579537280737445571031116312241759700888101048093616150131991301182479393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c08fc92a28eac964
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082E2AtanH1 = N3.frac (114342873156266656216192870601159557434429542356680493448007406333844440896018641701545151) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_7d5513e501fb3beb
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-37120277583980800225 : Int) * (114342873156266656216192870601159557434429542356680493448007406333844440896018641701545151 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-4244439191310525130431124612757482469768469112728224829121526959579094703535550272249789730512719899948458975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH1) = N3.frac (-4244439191310525130431124612757482469768469112728224829121526959579094703535550272249789730512719899948458975) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-4244439191310525130431124612757482469768469112728224829121526959579094703535550272249789730512719899948458975 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1623295570670955901796978928962253077501579537280737445571031116312241759700888101048093616150131991301182479393 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH1)) = N3.frac (1623295570670955901796978928962253077501579537280737445571031116312241759700888101048093616150131991301182479393) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1623295570670955901796978928962253077501579537280737445571031116312241759700888101048093616150131991301182479393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1623295570670955901796978928962253077501579537280737445571031116312241759700888101048093616150131991301182479393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082E2AtanDown ^ 2)) * q11EdgeS001G038082E2AtanH1)) = q11EdgeS001G038082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082E2AtanDown ^ 2) 0 5 q11EdgeS001G038082E2AtanH1 q11EdgeS001G038082E2AtanH0 q11EdgeS001G038082E2AtanH1_exact hBridge33
theorem q11EdgeS001G038082E2AtanP0_exact : (q11EdgeS001G038082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G038082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3476d098032e45d8 : q11EdgeS001G038082E2AtanP1 = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanP1_exact : (q11EdgeS001G038082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G038082E2AtanP1 = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_3476d098032e45d8
  have hBridge2 : q11EdgeS001G038082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge10 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (37120277583980800225 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E2AtanP0 * (q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37120277583980800225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (37120277583980800225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082E2AtanP0 * (q11EdgeS001G038082E2AtanDown ^ 2)) = q11EdgeS001G038082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E2AtanDown ^ 2) 0 q11EdgeS001G038082E2AtanP0 q11EdgeS001G038082E2AtanP1 q11EdgeS001G038082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_029e5a6f77b41909 : q11EdgeS001G038082E2AtanP2 = N3.frac (1377915007911787475100899681431360050625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanP2_exact : (q11EdgeS001G038082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G038082E2AtanP2 = N3.frac (1377915007911787475100899681431360050625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_029e5a6f77b41909
  have hBridge2 : q11EdgeS001G038082E2AtanP1 = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_3476d098032e45d8
  have hBridge3 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge10 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37120277583980800225 : Int) * (37120277583980800225 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1377915007911787475100899681431360050625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E2AtanP1 * (q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (1377915007911787475100899681431360050625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1377915007911787475100899681431360050625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1377915007911787475100899681431360050625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082E2AtanP1 * (q11EdgeS001G038082E2AtanDown ^ 2)) = q11EdgeS001G038082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E2AtanDown ^ 2) 1 q11EdgeS001G038082E2AtanP1 q11EdgeS001G038082E2AtanP2 q11EdgeS001G038082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4145062af25add46 : q11EdgeS001G038082E2AtanP3 = N3.frac (51148587580818651603238855043499500145667238899084011390625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanP3_exact : (q11EdgeS001G038082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G038082E2AtanP3 = N3.frac (51148587580818651603238855043499500145667238899084011390625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_4145062af25add46
  have hBridge2 : q11EdgeS001G038082E2AtanP2 = N3.frac (1377915007911787475100899681431360050625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_029e5a6f77b41909
  have hBridge3 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge10 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1377915007911787475100899681431360050625 : Int) * (37120277583980800225 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (51148587580818651603238855043499500145667238899084011390625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E2AtanP2 * (q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (51148587580818651603238855043499500145667238899084011390625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51148587580818651603238855043499500145667238899084011390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (51148587580818651603238855043499500145667238899084011390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082E2AtanP2 * (q11EdgeS001G038082E2AtanDown ^ 2)) = q11EdgeS001G038082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E2AtanDown ^ 2) 2 q11EdgeS001G038082E2AtanP2 q11EdgeS001G038082E2AtanP3 q11EdgeS001G038082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_101d5d59b9f29e09 : q11EdgeS001G038082E2AtanP4 = N3.frac (1898649769028541340103693420242454264884323537213431787944484194525202562890625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanP4_exact : (q11EdgeS001G038082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G038082E2AtanP4 = N3.frac (1898649769028541340103693420242454264884323537213431787944484194525202562890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_101d5d59b9f29e09
  have hBridge2 : q11EdgeS001G038082E2AtanP3 = N3.frac (51148587580818651603238855043499500145667238899084011390625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_4145062af25add46
  have hBridge3 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge10 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51148587580818651603238855043499500145667238899084011390625 : Int) * (37120277583980800225 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (1898649769028541340103693420242454264884323537213431787944484194525202562890625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E2AtanP3 * (q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (1898649769028541340103693420242454264884323537213431787944484194525202562890625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1898649769028541340103693420242454264884323537213431787944484194525202562890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (1898649769028541340103693420242454264884323537213431787944484194525202562890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082E2AtanP3 * (q11EdgeS001G038082E2AtanDown ^ 2)) = q11EdgeS001G038082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E2AtanDown ^ 2) 3 q11EdgeS001G038082E2AtanP3 q11EdgeS001G038082E2AtanP4 q11EdgeS001G038082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a258af0cb53e725 : q11EdgeS001G038082E2AtanP5 = N3.frac (70478406461100486914899301140726077503593117784093772408806976065169790409302277310213076650390625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanP5_exact : (q11EdgeS001G038082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G038082E2AtanP5 = N3.frac (70478406461100486914899301140726077503593117784093772408806976065169790409302277310213076650390625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8a258af0cb53e725
  have hBridge2 : q11EdgeS001G038082E2AtanP4 = N3.frac (1898649769028541340103693420242454264884323537213431787944484194525202562890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_101d5d59b9f29e09
  have hBridge3 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge10 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1898649769028541340103693420242454264884323537213431787944484194525202562890625 : Int) * (37120277583980800225 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (70478406461100486914899301140726077503593117784093772408806976065169790409302277310213076650390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E2AtanP4 * (q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (70478406461100486914899301140726077503593117784093772408806976065169790409302277310213076650390625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70478406461100486914899301140726077503593117784093772408806976065169790409302277310213076650390625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (70478406461100486914899301140726077503593117784093772408806976065169790409302277310213076650390625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082E2AtanP4 * (q11EdgeS001G038082E2AtanDown ^ 2)) = q11EdgeS001G038082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E2AtanDown ^ 2) 4 q11EdgeS001G038082E2AtanP4 q11EdgeS001G038082E2AtanP5 q11EdgeS001G038082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_95f975933ff5cb89 : q11EdgeS001G038082E2AtanP6 = N3.frac (2616178011512676002852210168150203333511315105512866262147632178805596392125519864205798521817825225757504746337890625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanP6_exact : (q11EdgeS001G038082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G038082E2AtanP6 = N3.frac (2616178011512676002852210168150203333511315105512866262147632178805596392125519864205798521817825225757504746337890625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_95f975933ff5cb89
  have hBridge2 : q11EdgeS001G038082E2AtanP5 = N3.frac (70478406461100486914899301140726077503593117784093772408806976065169790409302277310213076650390625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8a258af0cb53e725
  have hBridge3 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6092641265 : Int) * (6092641265 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37120277583980800225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082E2AtanDown ^ 2) = (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanDown) := pow_two q11EdgeS001G038082E2AtanDown
  have hBridge10 : (q11EdgeS001G038082E2AtanDown ^ 2) = N3.frac (37120277583980800225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70478406461100486914899301140726077503593117784093772408806976065169790409302277310213076650390625 : Int) * (37120277583980800225 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (2616178011512676002852210168150203333511315105512866262147632178805596392125519864205798521817825225757504746337890625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082E2AtanP5 * (q11EdgeS001G038082E2AtanDown ^ 2)) = N3.frac (2616178011512676002852210168150203333511315105512866262147632178805596392125519864205798521817825225757504746337890625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2616178011512676002852210168150203333511315105512866262147632178805596392125519864205798521817825225757504746337890625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (2616178011512676002852210168150203333511315105512866262147632178805596392125519864205798521817825225757504746337890625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082E2AtanP5 * (q11EdgeS001G038082E2AtanDown ^ 2)) = q11EdgeS001G038082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082E2AtanDown ^ 2) 5 q11EdgeS001G038082E2AtanP5 q11EdgeS001G038082E2AtanP6 q11EdgeS001G038082E2AtanP5_exact hBridge19
def q11EdgeS001G038082E2AtanSeries : QI := ⟨((607164332607703405592438530379850358706195811764686714978456994604609857189773009524453252473176716925394458021256259864620177633275862846559835 : Rat) / (9009 * 2 ^ 468)), ((607164332613970242966697941143327218002278629417072808133190361493953950967482091474256829084519052379655962738735358465929145451743805147425189 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS001G038082E2AtanShifted : QI := ⟨((1091589690268874032757251157021450178710351191498223954717805433615981417401304156743820175967522787942402796527408777912489185855133119342659464914113780580119 : Rat) / (4295825958251953125 * 2 ^ 468)), ((1091589690271862293688262238213486659784151298029999826482064626721754819116826403384569148714777991135920058490722268321813980610146568948641595262073177047273 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS001G038082E2AtanPositive : QI := ⟨((4051268222251694420074348826955962984041483648602680519616596418656391010345087293362498454395201081789525411929925150699135554010228861824168786352032012369687 : Rat) / (4295825958251953125 * 2 ^ 468)), ((4051268222254682681021730133315947271307680900597613973505835499308244533073299403014293375508990289711156811832939381013802622658119441422658949765171882426601 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS001G038082E2AtanValue : QI := ⟨((1360523899917 : Rat) / 1099511627776), ((1360523899919 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_86c4803a60ada923 : q11EdgeS001G038082E2AtanSeries.lo = N3.frac (607164332607703405592438530379850358706195811764686714978456994604609857189773009524453252473176716925394458021256259864620177633275862846559835) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33cb65697583d117 : q11EdgeS001G038082E2AtanSeries.hi = N3.frac (607164332613970242966697941143327218002278629417072808133190361493953950967482091474256829084519052379655962738735358465929145451743805147425189) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanSeries_exact : atser q11EdgeS001G038082E2AtanRatio = q11EdgeS001G038082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082E2AtanRatio q11EdgeS001G038082E2AtanDown q11EdgeS001G038082E2AtanUp q11EdgeS001G038082E2AtanH0 q11EdgeS001G038082E2AtanP6 q11EdgeS001G038082E2AtanSeries
    q11EdgeS001G038082E2AtanDown_exact q11EdgeS001G038082E2AtanUp_exact q11EdgeS001G038082E2AtanH0_exact q11EdgeS001G038082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E2AtanDown = N3.frac (6092641265) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G038082E2AtanUp = N3.frac (97482260241) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082E2AtanH0 = N3.frac (1623295570670955901796978928962253077501579537280737445571031116312241759700888101048093616150131991301182479393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c08fc92a28eac964
  have hBridge7 : q11EdgeS001G038082E2AtanP6 = N3.frac (2616178011512676002852210168150203333511315105512866262147632178805596392125519864205798521817825225757504746337890625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_95f975933ff5cb89
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (6092641265 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6092641265 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (6092641265 : Int) * (1623295570670955901796978928962253077501579537280737445571031116312241759700888101048093616150131991301182479393 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (9890157579161589664283561474930926727359366591516226850516755667842978769809844901593104915339364605398205417244803952145 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanH0) = N3.frac (9890157579161589664283561474930926727359366591516226850516755667842978769809844901593104915339364605398205417244803952145) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6092641265 : Int) * (2616178011512676002852210168150203333511315105512866262147632178805596392125519864205798521817825225757504746337890625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (15939434109527774885552633366924517547891595756265517977186971334632834991599063384237444526303284783008114300971590054931640625 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanP6) = N3.frac (15939434109527774885552633366924517547891595756265517977186971334632834991599063384237444526303284783008114300971590054931640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15939434109527774885552633366924517547891595756265517977186971334632834991599063384237444526303284783008114300971590054931640625 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (15939434109527774885552633366924517547891595756265517977186971334632834991599063384237444526303284783008114300971590054931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanP6) / (13 : Rat)) = N3.frac (15939434109527774885552633366924517547891595756265517977186971334632834991599063384237444526303284783008114300971590054931640625) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((9890157579161589664283561474930926727359366591516226850516755667842978769809844901593104915339364605398205417244803952145 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (15939434109527774885552633366924517547891595756265517977186971334632834991599063384237444526303284783008114300971590054931640625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (607164332607703405592438530379850358706195811764686714978456994604609857189773009524453252473176716925394458021256259864620177633275862846559835 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanH0) - ((q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanP6) / (13 : Rat))) = N3.frac (607164332607703405592438530379850358706195811764686714978456994604609857189773009524453252473176716925394458021256259864620177633275862846559835) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((9890157579161589664283561474930926727359366591516226850516755667842978769809844901593104915339364605398205417244803952145 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (15939434109527774885552633366924517547891595756265517977186971334632834991599063384237444526303284783008114300971590054931640625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (607164332607725497648114335875841734656042369146008092730175178612526238332042810633751608775027270023507914373965509111041324257091998100466085 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanH0) + ((q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanP6) / (13 : Rat))) = N3.frac (607164332607725497648114335875841734656042369146008092730175178612526238332042810633751608775027270023507914373965509111041324257091998100466085) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((97482260241 : Int) * 68719476736 - (6092641265 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G038082E2AtanUp - q11EdgeS001G038082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((607164332607725497648114335875841734656042369146008092730175178612526238332042810633751608775027270023507914373965509111041324257091998100466085 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (607164332613970242966697941143327218002278629417072808133190361493953950967482091474256829084519052379655962738735358465929145451743805147425189 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanH0) + ((q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G038082E2AtanUp - q11EdgeS001G038082E2AtanDown)) = N3.frac (607164332613970242966697941143327218002278629417072808133190361493953950967482091474256829084519052379655962738735358465929145451743805147425189) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082E2AtanSeries.lo = N3.frac (607164332607703405592438530379850358706195811764686714978456994604609857189773009524453252473176716925394458021256259864620177633275862846559835) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_86c4803a60ada923
  have hBridge52 : q11EdgeS001G038082E2AtanSeries.hi = N3.frac (607164332613970242966697941143327218002278629417072808133190361493953950967482091474256829084519052379655962738735358465929145451743805147425189) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_33cb65697583d117
  have hInt53 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (607164332607703405592438530379850358706195811764686714978456994604609857189773009524453252473176716925394458021256259864620177633275862846559835 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (607164332607703405592438530379850358706195811764686714978456994604609857189773009524453252473176716925394458021256259864620177633275862846559835 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanH0) - ((q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanP6) / (13 : Rat))) = q11EdgeS001G038082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (607164332613970242966697941143327218002278629417072808133190361493953950967482091474256829084519052379655962738735358465929145451743805147425189 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (607164332613970242966697941143327218002278629417072808133190361493953950967482091474256829084519052379655962738735358465929145451743805147425189 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanH0) + ((q11EdgeS001G038082E2AtanDown * q11EdgeS001G038082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G038082E2AtanUp - q11EdgeS001G038082E2AtanDown)) = q11EdgeS001G038082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_be4a4364ee9a4c50 : q11EdgeS001G038082E2AtanShifted.lo = N3.frac (1091589690268874032757251157021450178710351191498223954717805433615981417401304156743820175967522787942402796527408777912489185855133119342659464914113780580119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4cfedb791a5c5a5b : q11EdgeS001G038082E2AtanShifted.hi = N3.frac (1091589690271862293688262238213486659784151298029999826482064626721754819116826403384569148714777991135920058490722268321813980610146568948641595262073177047273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanShifted_exact : atanS q11EdgeS001G038082E2AtanReduced = q11EdgeS001G038082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082E2AtanReduced q11EdgeS001G038082E2AtanRatio q11EdgeS001G038082E2AtanIndex q11EdgeS001G038082E2AtanSeries q11EdgeS001G038082E2AtanShifted
    q11EdgeS001G038082E2AtanIndex_exact q11EdgeS001G038082E2AtanRatio_exact q11EdgeS001G038082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G038082E2AtanSeries.lo = N3.frac (607164332607703405592438530379850358706195811764686714978456994604609857189773009524453252473176716925394458021256259864620177633275862846559835) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_86c4803a60ada923
  have hBridge9 : q11EdgeS001G038082E2AtanSeries.hi = N3.frac (607164332613970242966697941143327218002278629417072808133190361493953950967482091474256829084519052379655962738735358465929145451743805147425189) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_33cb65697583d117
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (607164332607703405592438530379850358706195811764686714978456994604609857189773009524453252473176716925394458021256259864620177633275862846559835 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1091589690268874032757251157021450178710351191498223954717805433615981417401304156743820175967522787942402796527408777912489185855133119342659464914113780580119 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G038082E2AtanSeries.lo) = N3.frac (1091589690268874032757251157021450178710351191498223954717805433615981417401304156743820175967522787942402796527408777912489185855133119342659464914113780580119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (607164332613970242966697941143327218002278629417072808133190361493953950967482091474256829084519052379655962738735358465929145451743805147425189 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1091589690271862293688262238213486659784151298029999826482064626721754819116826403384569148714777991135920058490722268321813980610146568948641595262073177047273 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G038082E2AtanSeries.hi) = N3.frac (1091589690271862293688262238213486659784151298029999826482064626721754819116826403384569148714777991135920058490722268321813980610146568948641595262073177047273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G038082E2AtanShifted.lo = N3.frac (1091589690268874032757251157021450178710351191498223954717805433615981417401304156743820175967522787942402796527408777912489185855133119342659464914113780580119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_be4a4364ee9a4c50
  have hBridge21 : q11EdgeS001G038082E2AtanShifted.hi = N3.frac (1091589690271862293688262238213486659784151298029999826482064626721754819116826403384569148714777991135920058490722268321813980610146568948641595262073177047273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4cfedb791a5c5a5b
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1091589690268874032757251157021450178710351191498223954717805433615981417401304156743820175967522787942402796527408777912489185855133119342659464914113780580119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1091589690268874032757251157021450178710351191498223954717805433615981417401304156743820175967522787942402796527408777912489185855133119342659464914113780580119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G038082E2AtanSeries.lo) = q11EdgeS001G038082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1091589690271862293688262238213486659784151298029999826482064626721754819116826403384569148714777991135920058490722268321813980610146568948641595262073177047273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1091589690271862293688262238213486659784151298029999826482064626721754819116826403384569148714777991135920058490722268321813980610146568948641595262073177047273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G038082E2AtanSeries.hi) = q11EdgeS001G038082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G038082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9b0cc04b8474b02c : q11EdgeS001G038082E2AtanPositive.lo = N3.frac (4051268222251694420074348826955962984041483648602680519616596418656391010345087293362498454395201081789525411929925150699135554010228861824168786352032012369687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e2bb7242f7a8a69 : q11EdgeS001G038082E2AtanPositive.hi = N3.frac (4051268222254682681021730133315947271307680900597613973505835499308244533073299403014293375508990289711156811832939381013802622658119441422658949765171882426601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082E2AtanPositive_exact : atanP q11EdgeS001G038082E2AtanMagnitude = q11EdgeS001G038082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082E2AtanMagnitude q11EdgeS001G038082E2AtanReduced q11EdgeS001G038082E2AtanShifted q11EdgeS001G038082E2AtanPositive
    q11EdgeS001G038082E2AtanReduced_exact q11EdgeS001G038082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E2AtanMagnitude = N3.frac (498233060473032818441) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (1 : Int) * 172556097175000000000 < (498233060473032818441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325676963298032818440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082E2AtanShifted.lo = N3.frac (1091589690268874032757251157021450178710351191498223954717805433615981417401304156743820175967522787942402796527408777912489185855133119342659464914113780580119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_be4a4364ee9a4c50
  have hBridge24 : q11EdgeS001G038082E2AtanShifted.hi = N3.frac (1091589690271862293688262238213486659784151298029999826482064626721754819116826403384569148714777991135920058490722268321813980610146568948641595262073177047273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4cfedb791a5c5a5b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (1091589690271862293688262238213486659784151298029999826482064626721754819116826403384569148714777991135920058490722268321813980610146568948641595262073177047273 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4051268222251694420074348826955962984041483648602680519616596418656391010345087293362498454395201081789525411929925150699135554010228861824168786352032012369687 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082E2AtanShifted.hi) = N3.frac (4051268222251694420074348826955962984041483648602680519616596418656391010345087293362498454395201081789525411929925150699135554010228861824168786352032012369687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (1091589690268874032757251157021450178710351191498223954717805433615981417401304156743820175967522787942402796527408777912489185855133119342659464914113780580119 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4051268222254682681021730133315947271307680900597613973505835499308244533073299403014293375508990289711156811832939381013802622658119441422658949765171882426601 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082E2AtanShifted.lo) = N3.frac (4051268222254682681021730133315947271307680900597613973505835499308244533073299403014293375508990289711156811832939381013802622658119441422658949765171882426601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082E2AtanPositive.lo = N3.frac (4051268222251694420074348826955962984041483648602680519616596418656391010345087293362498454395201081789525411929925150699135554010228861824168786352032012369687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b0cc04b8474b02c
  have hBridge46 : q11EdgeS001G038082E2AtanPositive.hi = N3.frac (4051268222254682681021730133315947271307680900597613973505835499308244533073299403014293375508990289711156811832939381013802622658119441422658949765171882426601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7e2bb7242f7a8a69
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (4051268222251694420074348826955962984041483648602680519616596418656391010345087293362498454395201081789525411929925150699135554010228861824168786352032012369687 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4051268222251694420074348826955962984041483648602680519616596418656391010345087293362498454395201081789525411929925150699135554010228861824168786352032012369687 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082E2AtanShifted.hi) = q11EdgeS001G038082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (4051268222254682681021730133315947271307680900597613973505835499308244533073299403014293375508990289711156811832939381013802622658119441422658949765171882426601 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4051268222254682681021730133315947271307680900597613973505835499308244533073299403014293375508990289711156811832939381013802622658119441422658949765171882426601 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082E2AtanShifted.lo) = q11EdgeS001G038082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082E2AtanValue_exact : atanI q11EdgeS001G038082E2AtanArgument = q11EdgeS001G038082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082E2AtanArgument q11EdgeS001G038082E2AtanMagnitude q11EdgeS001G038082E2AtanPositive q11EdgeS001G038082E2AtanValue
    q11EdgeS001G038082E2AtanMagnitude_exact q11EdgeS001G038082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E2AtanArgument = N3.frac (498233060473032818441) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (0 : Int) * 172556097175000000000 ≤ (498233060473032818441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498233060473032818441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082E2AtanPositive.lo = N3.frac (4051268222251694420074348826955962984041483648602680519616596418656391010345087293362498454395201081789525411929925150699135554010228861824168786352032012369687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b0cc04b8474b02c
  have hBridge10 : q11EdgeS001G038082E2AtanPositive.hi = N3.frac (4051268222254682681021730133315947271307680900597613973505835499308244533073299403014293375508990289711156811832939381013802622658119441422658949765171882426601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7e2bb7242f7a8a69
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1360523899917 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (4051268222251694420074348826955962984041483648602680519616596418656391010345087293362498454395201081789525411929925150699135554010228861824168786352032012369687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1987158113154253582887632891885055709015788734107053661596830426328209231821875541123235059889216805195655070009009867837222863128415770109090885855520449626112 rfl
  have hInt13 : (4051268222251694420074348826955962984041483648602680519616596418656391010345087293362498454395201081789525411929925150699135554010228861824168786352032012369687 : Int) * 1099511627776 < ((1360523899917 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1286886920435307655591796200746460715980188775108970540941142175880980441484925404499592528050931175872799708566416130664383749907678947842909114144479550373887 rfl
  have hBridge14 : (rdn q11EdgeS001G038082E2AtanPositive.lo) = N3.frac (1360523899917) 1099511627776 := root129_rdn_cert (1360523899917 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1360523899919 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (4051268222254682681021730133315947271307680900597613973505835499308244533073299403014293375508990289711156811832939381013802622658119441422658949765171882426601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1998740738039364384827868921093268846467156415446129036612071750535328679955108869452290393203723172963985193604937205880122813164337138462749399298154352869375 rfl
  have hInt17 : (4051268222254682681021730133315947271307680900597613973505835499308244533073299403014293375508990289711156811832939381013802622658119441422658949765171882426601 : Int) * 1099511627776 ≤ (1360523899919 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1275304295550196853651560171538247578528821093769895165925900851673860993351692076170537194736424808104469584970488792621483799871757579489250600701845647130624 rfl
  have hBridge18 : (rup q11EdgeS001G038082E2AtanPositive.hi) = N3.frac (1360523899919) 1099511627776 := root129_rup_cert (1360523899919 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082E2AtanValue.lo = N3.frac (1360523899917) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G038082E2AtanValue.hi = N3.frac (1360523899919) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1360523899917 : Int) * 1099511627776 = (1360523899917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082E2AtanPositive.lo) = q11EdgeS001G038082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1360523899919 : Int) * 1099511627776 = (1360523899919 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082E2AtanPositive.hi) = q11EdgeS001G038082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082E2 : EV := ⟨⟨((-39252354589 : Rat) / 68719476736), ((-628037673319 : Rat) / 1099511627776)⟩, ⟨((-953075058773 : Rat) / 1099511627776), ((-1906150117023 : Rat) / 2199023255552)⟩, ⟨((1360523899917 : Rat) / 1099511627776), ((1360523899919 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G038082E2AtU_exact : edge q11EdgeS001G038082E2U q11EdgeS001G038082Y = q11EdgeS001G038082E2 := by
  refine q11Edge082_exact q11EdgeS001G038082E2U q11EdgeS001G038082Y q11EdgeS001G038082E2LogArgument q11EdgeS001G038082E2AtanArgument q11EdgeS001G038082E2LogValue q11EdgeS001G038082E2AtanValue q11EdgeS001G038082E2
    q11EdgeS001G038082E2LogArgument_exact q11EdgeS001G038082E2AtanArgument_exact q11EdgeS001G038082E2LogValue_exact q11EdgeS001G038082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082E2U = N3.frac (498233060473032818441) (1254542340027424045000) := rfl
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
  have hInt18 : (0 : Int) * 1254542340027424045000 ≤ (498233060473032818441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498233060473032818441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082E2LogValue.lo = N3.frac (-953075058773) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G038082E2LogValue.hi = N3.frac (-1906150117023) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-953075058773 : Int) * (1099511627776 : Int) = (-953075058773 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.lo) = N3.frac (-953075058773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1906150117023 : Int) * (2199023255552 : Int) = (-1906150117023 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.hi) = N3.frac (-1906150117023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082E2AtanValue.lo = N3.frac (1360523899917) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G038082E2AtanValue.hi = N3.frac (1360523899919) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-953075058773 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2052586686549 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2052586686549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (498233060473032818441 : Int) * (-2052586686549 : Int) * (1379383890397465092198152273920000 : Int) = (-1022666546725509975372746893850109 : Int) * 1254542340027424045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1022666546725509975372746893850109) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (331582665960929108701478912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (1360523899917 : Int) * (331582665960929108701478912 : Int) = (56434301510333612123671875 : Int) * 250908468005484809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082E2AtanValue.lo) = N3.frac (56434301510333612123671875) (331582665960929108701478912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (331582665960929108701478912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1022666546725509975372746893850109 : Int) * 331582665960929108701478912 + (56434301510333612123671875 : Int) * 1379383890397465092198152273920000) * (1379383890397465092198152273920000 : Int) = (-787899852442522148938271893850109 : Int) * 1379383890397465092198152273920000 * 331582665960929108701478912 := rfl
  have hBridge57 : ((q11EdgeS001G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082E2AtanValue.lo)) = N3.frac (-787899852442522148938271893850109) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1906150117023 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4105173372575 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4105173372575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110350711231797207375852181913600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (498233060473032818441 : Int) * (-4105173372575 : Int) * (110350711231797207375852181913600 : Int) = (-81813323727617762404723904946223 : Int) * 1254542340027424045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.hi) - (1 : Rat))) = N3.frac (-81813323727617762404723904946223) (110350711231797207375852181913600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4310574657492078413119225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (1360523899919 : Int) * (4310574657492078413119225856 : Int) = (733645919635415433215078125 : Int) * 250908468005484809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082E2AtanValue.hi) = N3.frac (733645919635415433215078125) (4310574657492078413119225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110350711231797207375852181913600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4310574657492078413119225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110350711231797207375852181913600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-81813323727617762404723904946223 : Int) * 4310574657492078413119225856 + (733645919635415433215078125 : Int) * 110350711231797207375852181913600) * (110350711231797207375852181913600 : Int) = (-63031988184951127314417904946223 : Int) * 110350711231797207375852181913600 * 4310574657492078413119225856 := rfl
  have hBridge77 : ((q11EdgeS001G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082E2AtanValue.hi)) = N3.frac (-63031988184951127314417904946223) (110350711231797207375852181913600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1379383890397465092198152273920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-628037673424 : Int) * 1379383890397465092198152273920000 ≤ (-787899852442522148938271893850109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222053673330367952788321957052416 rfl
  have hInt80 : (-787899852442522148938271893850109 : Int) * 1099511627776 < ((-628037673424 : Int)+1) * 1379383890397465092198152273920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157330217067097139409830316867583 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082E2AtanValue.lo))) = N3.frac (-628037673424) 1099511627776 := root129_rdn_cert (-628037673424 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110350711231797207375852181913600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-628037673319 : Int)-1) * 110350711231797207375852181913600 < (-63031988184951127314417904946223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31895581921901059921436792061951 rfl
  have hInt84 : (-63031988184951127314417904946223 : Int) * 1099511627776 ≤ (-628037673319 : Int) * 110350711231797207375852181913600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78455129309896147454415389851648 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082E2AtanValue.hi))) = N3.frac (-628037673319) 1099511627776 := root129_rup_cert (-628037673319 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082E2.g.lo = N3.frac (-39252354589) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-628037673424 : Int) * 68719476736 = (-39252354589 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082E2AtanValue.lo))) = q11EdgeS001G038082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082E2.g.hi = N3.frac (-628037673319) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-628037673319 : Int) * 1099511627776 = (-628037673319 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082E2AtanValue.hi))) = q11EdgeS001G038082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082E2.l.lo = N3.frac (-953075058773) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-953075058773 : Int) * 1099511627776 = (-953075058773 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.lo) = q11EdgeS001G038082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082E2.l.hi = N3.frac (-1906150117023) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1906150117023 : Int) * 2199023255552 = (-1906150117023 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082E2LogValue.hi) = q11EdgeS001G038082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082E2.a.lo = N3.frac (1360523899917) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1360523899917 : Int) * 1099511627776 = (1360523899917 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G038082E2AtanValue.lo = q11EdgeS001G038082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082E2.a.hi = N3.frac (1360523899919) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1360523899919 : Int) * 1099511627776 = (1360523899919 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G038082E2AtanValue.hi = q11EdgeS001G038082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082E2_exact : edge (q11EdgeS001G038082X - 2) q11EdgeS001G038082Y = q11EdgeS001G038082E2 := by
  rw [q11EdgeS001G038082E2U_exact]
  exact q11EdgeS001G038082E2AtU_exact

end Li2Lean.P0.Q11Data
end
