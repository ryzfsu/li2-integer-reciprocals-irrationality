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
def q11EdgeS001G038082F01U : Rat := ((4889131250569016975941 : Rat) / 1254542340027424045000)
def q11EdgeS001G038082F01LogArgument : Rat := ((23933379991962827901011687831409040572835481 : Rat) / 1573876482921484851173882678244162025000000)
def q11EdgeS001G038082F01AtanArgument : Rat := ((4889131250569016975941 : Rat) / 172556097175000000000)
theorem q11EdgeS001G038082F01U_exact : q11EdgeS001G038082X + frequencyEdge 1 = q11EdgeS001G038082F01U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 2 + (3 : Int) * 1254542340027424045000) * (1254542340027424045000 : Int) = (4889131250569016975941 : Int) * 1254542340027424045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G038082X + frequencyEdge 1) = N3.frac (4889131250569016975941) (1254542340027424045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082F01U = N3.frac (4889131250569016975941) (1254542340027424045000) := rfl
  have hInt9 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4889131250569016975941 : Int) * 1254542340027424045000 = (4889131250569016975941 : Int) * 1254542340027424045000 := rfl
  have hBridge12 : (q11EdgeS001G038082X + frequencyEdge 1) = q11EdgeS001G038082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082F01LogArgument_exact : q11EdgeS001G038082F01U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082F01LogArgument := by
  have hBridge1 : q11EdgeS001G038082F01U = N3.frac (4889131250569016975941) (1254542340027424045000) := rfl
  have hInt2 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4889131250569016975941 : Int) * (4889131250569016975941 : Int) * (1573876482921484851173882678244162025000000 : Int) = (23903604385290559858031062831409040572835481 : Int) * 1254542340027424045000 * 1254542340027424045000 := rfl
  have hBridge6 : (q11EdgeS001G038082F01U * q11EdgeS001G038082F01U) = N3.frac (23903604385290559858031062831409040572835481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01U ^ 2) = (q11EdgeS001G038082F01U * q11EdgeS001G038082F01U) := pow_two q11EdgeS001G038082F01U
  have hBridge8 : (q11EdgeS001G038082F01U ^ 2) = N3.frac (23903604385290559858031062831409040572835481) (1573876482921484851173882678244162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23903604385290559858031062831409040572835481 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 1573876482921484851173882678244162025000000) * (1573876482921484851173882678244162025000000 : Int) = (23933379991962827901011687831409040572835481 : Int) * 1573876482921484851173882678244162025000000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082F01U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (23933379991962827901011687831409040572835481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082F01LogArgument = N3.frac (23933379991962827901011687831409040572835481) (1573876482921484851173882678244162025000000) := rfl
  have hInt23 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23933379991962827901011687831409040572835481 : Int) * 1573876482921484851173882678244162025000000 = (23933379991962827901011687831409040572835481 : Int) * 1573876482921484851173882678244162025000000 := rfl
  have hBridge26 : ((q11EdgeS001G038082F01U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082F01AtanArgument_exact : q11EdgeS001G038082F01U / q11EdgeS001G038082Y = q11EdgeS001G038082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G038082F01U = N3.frac (4889131250569016975941) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4889131250569016975941 : Int) * 250908468005484809 * (172556097175000000000 : Int) = (4889131250569016975941 : Int) * 1254542340027424045000 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082F01U / q11EdgeS001G038082Y) = N3.frac (4889131250569016975941) (172556097175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082F01AtanArgument = N3.frac (4889131250569016975941) (172556097175000000000) := rfl
  have hInt10 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4889131250569016975941 : Int) * 172556097175000000000 = (4889131250569016975941 : Int) * 172556097175000000000 := rfl
  have hBridge13 : (q11EdgeS001G038082F01U / q11EdgeS001G038082Y) = q11EdgeS001G038082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082F01LogK : Int := 4
def q11EdgeS001G038082F01LogDown : Rat := ((1044992645495 : Rat) / 1099511627776)
def q11EdgeS001G038082F01LogUp : Rat := ((130624080687 : Rat) / 137438953472)
def q11EdgeS001G038082F01LogY : Rat := ((-54518982281 : Rat) / 2144504273271)
theorem q11EdgeS001G038082F01LogK_exact : logRed q11EdgeS001G038082F01LogArgument = q11EdgeS001G038082F01LogK := by
  have hBridge1 : q11EdgeS001G038082F01LogArgument = N3.frac (23933379991962827901011687831409040572835481) (1573876482921484851173882678244162025000000) := rfl
  have hInt2 : (1573876482921484851173882678244162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-582188307321319609518749148602286077237079 : Int) * 23933379991962827901011687831409040572835481 + (8853130558336121704074350387775897368649652 : Int) * 1573876482921484851173882678244162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082F01LogArgument.num = (23933379991962827901011687831409040572835481 : Int) ∧ q11EdgeS001G038082F01LogArgument.den = (1573876482921484851173882678244162025000000 : Nat) := N3.canonical hInt2 (-582188307321319609518749148602286077237079) (8853130558336121704074350387775897368649652) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23933379991962827901011687831409040572835481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23933379991962827901011687831409040572835481 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23933379991962827901011687831409040572835481 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1573876482921484851173882678244162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573876482921484851173882678244162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573876482921484851173882678244162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25182023726743757618782122851906592400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23933379991962827901011687831409040572835481 : Int) * 1 * (25182023726743757618782122851906592400000000 : Int) = (23933379991962827901011687831409040572835481 : Int) * 1573876482921484851173882678244162025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082F01LogArgument / pow2z (4 : Int)) = N3.frac (23933379991962827901011687831409040572835481) (25182023726743757618782122851906592400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25182023726743757618782122851906592400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25182023726743757618782122851906592399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23933379991962827901011687831409040572835481 : Int) * 3 ≤ (4 : Int) * 25182023726743757618782122851906592400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28927954931086546772093427913399247881493557 rfl
  have hBridge42 : (q11EdgeS001G038082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25182023726743757618782122851906592400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25182023726743757618782122851906592399999999 rfl
  have hInt45 : (2 : Int) * 25182023726743757618782122851906592400000000 ≤ (23933379991962827901011687831409040572835481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21436092522400968465470817790413936918506443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G038082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G038082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23933379991962827901011687831409040572835481 : Int) - (Nat.log2 1573876482921484851173882678244162025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G038082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G038082F01LogDown_exact : rdn (q11EdgeS001G038082F01LogArgument / pow2z q11EdgeS001G038082F01LogK) = q11EdgeS001G038082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G038082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G038082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F01LogArgument = N3.frac (23933379991962827901011687831409040572835481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25182023726743757618782122851906592400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23933379991962827901011687831409040572835481 : Int) * 1 * (25182023726743757618782122851906592400000000 : Int) = (23933379991962827901011687831409040572835481 : Int) * 1573876482921484851173882678244162025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F01LogArgument / pow2z q11EdgeS001G038082F01LogK) = N3.frac (23933379991962827901011687831409040572835481) (25182023726743757618782122851906592400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25182023726743757618782122851906592400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044992645495 : Int) * 25182023726743757618782122851906592400000000 ≤ (23933379991962827901011687831409040572835481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16780446697318025687761563214105964157920256 rfl
  have hInt18 : (23933379991962827901011687831409040572835481 : Int) * 1099511627776 < ((1044992645495 : Int)+1) * 25182023726743757618782122851906592400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8401577029425731931020559637800628242079743 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082F01LogArgument / pow2z q11EdgeS001G038082F01LogK)) = N3.frac (1044992645495) 1099511627776 := root129_rdn_cert (1044992645495 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082F01LogDown = N3.frac (1044992645495) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044992645495 : Int) * 1099511627776 = (1044992645495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082F01LogArgument / pow2z q11EdgeS001G038082F01LogK)) = q11EdgeS001G038082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082F01LogUp_exact : rup (q11EdgeS001G038082F01LogArgument / pow2z q11EdgeS001G038082F01LogK) = q11EdgeS001G038082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G038082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G038082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F01LogArgument = N3.frac (23933379991962827901011687831409040572835481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25182023726743757618782122851906592400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23933379991962827901011687831409040572835481 : Int) * 1 * (25182023726743757618782122851906592400000000 : Int) = (23933379991962827901011687831409040572835481 : Int) * 1573876482921484851173882678244162025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F01LogArgument / pow2z q11EdgeS001G038082F01LogK) = N3.frac (23933379991962827901011687831409040572835481) (25182023726743757618782122851906592400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25182023726743757618782122851906592400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044992645496 : Int)-1) * 25182023726743757618782122851906592400000000 < (23933379991962827901011687831409040572835481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16780446697318025687761563214105964157920255 rfl
  have hInt18 : (23933379991962827901011687831409040572835481 : Int) * 1099511627776 ≤ (1044992645496 : Int) * 25182023726743757618782122851906592400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8401577029425731931020559637800628242079744 rfl
  have hBridge19 : (rup (q11EdgeS001G038082F01LogArgument / pow2z q11EdgeS001G038082F01LogK)) = N3.frac (1044992645496) 1099511627776 := root129_rup_cert (1044992645496 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082F01LogUp = N3.frac (130624080687) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044992645496 : Int) * 137438953472 = (130624080687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082F01LogArgument / pow2z q11EdgeS001G038082F01LogK)) = q11EdgeS001G038082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082F01LogY_exact : logCoordinate q11EdgeS001G038082F01LogDown = q11EdgeS001G038082F01LogY := by
  have hBridge1 : q11EdgeS001G038082F01LogDown = N3.frac (1044992645495) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1044992645495 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-54518982281 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082F01LogDown - (1 : Rat)) = N3.frac (-54518982281) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1044992645495 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2144504273271 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082F01LogDown + (1 : Rat)) = N3.frac (2144504273271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54518982281 : Int) * 1099511627776 * (2144504273271 : Int) = (-54518982281 : Int) * 1099511627776 * (2144504273271 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082F01LogDown - (1 : Rat)) / (q11EdgeS001G038082F01LogDown + (1 : Rat))) = N3.frac (-54518982281) (2144504273271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082F01LogDown = ((q11EdgeS001G038082F01LogDown - (1 : Rat)) / (q11EdgeS001G038082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082F01LogDown = N3.frac (-54518982281) (2144504273271) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt23 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54518982281 : Int) * 2144504273271 = (-54518982281 : Int) * 2144504273271 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082F01LogDown = q11EdgeS001G038082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082F01LogH0 : Rat := ((88019919935269119795680701159244620542363726124541511424013518466421700643502648772263760892550710450510678798418202814919788 : Rat) / 88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265)
def q11EdgeS001G038082F01LogH1 : Rat := ((6380882565691588308978923447082850944072095266621277375598393130263184228221643391256793502977400243 : Rat) / 19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665)
def q11EdgeS001G038082F01LogH2 : Rat := ((832549872295517756856218256210224706782780136817902030053447135463802119008 : Rat) / 4160827545927448408837203322720360121637711531472631236544489256591816289065)
def q11EdgeS001G038082F01LogH3 : Rat := ((25862840062454535931683191080426625739439404663199 : Rat) / 180948871791242989297733183587659195025753678957893)
def q11EdgeS001G038082F01LogH4 : Rat := ((624872039922394842260500 : Rat) / 5620876039872597588381539)
def q11EdgeS001G038082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082F01LogP1 : Rat := ((2972319428955991962961 : Rat) / 4598898578077579845039441)
def q11EdgeS001G038082F01LogP2 : Rat := ((8834682787749274153955594045862025995887521 : Rat) / 21149868131443985762072709769986139678334845592481)
def q11EdgeS001G038082F01LogP3 : Rat := ((26259499298690253701098663553339773749748008862234910114154109681 : Rat) / 97266098476226066700090467284372054791530918917542028906234813790458043121)
def q11EdgeS001G038082F01LogP4 : Rat := ((78051619960153286310952361116459730534191414479954217403443133932410762372004483525441 : Rat) / 447316921977469913800955829095007676638327052506138730207481429831590276027387986693039951923735361)
def q11EdgeS001G038082F01LogP5 : Rat := ((231994346469052920138083060911787425583504026849859196394394332361438697962783281504749299285527327173190801 : Rat) / 2057165156432226112107530173590396735934346786752160474188937354129795144725808525848604085238559227783427687871223091373201)
def q11EdgeS001G038082F01LogP6 : Rat := ((689561303417913925963360964987208351840676246768800853956370766758528411316709595977668597544517722249947882885488177061777921761 : Rat) / 9460693912786906774402338604134066947631908108792251434729776935857593540421410524819235614126744635889152692357447750133742185034660680680695420641)
theorem q11EdgeS001G038082F01LogH6_exact : hsum (q11EdgeS001G038082F01LogY ^ 2) 6 0 = q11EdgeS001G038082F01LogH6 := by
  have hBridge1 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt2 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge6 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge8 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082F01LogH5_exact : hsum (q11EdgeS001G038082F01LogY ^ 2) 5 1 = q11EdgeS001G038082F01LogH5 := by
  have hBridge1 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt2 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge6 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge8 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2972319428955991962961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4598898578077579845039441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH6)) = q11EdgeS001G038082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F01LogY ^ 2) 5 0 q11EdgeS001G038082F01LogH6 q11EdgeS001G038082F01LogH5 q11EdgeS001G038082F01LogH6_exact hBridge32
theorem q11EdgeS001G038082F01LogH4_exact : hsum (q11EdgeS001G038082F01LogY ^ 2) 4 2 = q11EdgeS001G038082F01LogH4 := by
  have hBridge1 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt2 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge6 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge8 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F01LogH4 = N3.frac (624872039922394842260500) (5620876039872597588381539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50587884358853378295433851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2972319428955991962961 : Int) * (1 : Int) * (50587884358853378295433851 : Int) = (2972319428955991962961 : Int) * 4598898578077579845039441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH5) = N3.frac (2972319428955991962961) (50587884358853378295433851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50587884358853378295433851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5620876039872597588381539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50587884358853378295433851 + (2972319428955991962961 : Int) * 9) * (5620876039872597588381539 : Int) = (624872039922394842260500 : Int) * 9 * 50587884358853378295433851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH5)) = N3.frac (624872039922394842260500) (5620876039872597588381539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5620876039872597588381539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5620876039872597588381539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (624872039922394842260500 : Int) * 5620876039872597588381539 = (624872039922394842260500 : Int) * 5620876039872597588381539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH5)) = q11EdgeS001G038082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F01LogY ^ 2) 4 1 q11EdgeS001G038082F01LogH5 q11EdgeS001G038082F01LogH4 q11EdgeS001G038082F01LogH5_exact hBridge32
theorem q11EdgeS001G038082F01LogH3_exact : hsum (q11EdgeS001G038082F01LogY ^ 2) 3 3 = q11EdgeS001G038082F01LogH3 := by
  have hBridge1 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt2 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge6 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge8 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F01LogH3 = N3.frac (25862840062454535931683191080426625739439404663199) (180948871791242989297733183587659195025753678957893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F01LogH4 = N3.frac (624872039922394842260500) (5620876039872597588381539) := rfl
  have hInt19 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5620876039872597588381539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25849838827320427042533311941094170717964811279699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2972319428955991962961 : Int) * (624872039922394842260500 : Int) * (25849838827320427042533311941094170717964811279699 : Int) = (1857319304872698449982734190350717353513340500 : Int) * 4598898578077579845039441 * 5620876039872597588381539 := rfl
  have hBridge23 : ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH4) = N3.frac (1857319304872698449982734190350717353513340500) (25849838827320427042533311941094170717964811279699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25849838827320427042533311941094170717964811279699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180948871791242989297733183587659195025753678957893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25849838827320427042533311941094170717964811279699 + (1857319304872698449982734190350717353513340500 : Int) * 7) * (180948871791242989297733183587659195025753678957893 : Int) = (25862840062454535931683191080426625739439404663199 : Int) * 7 * 25849838827320427042533311941094170717964811279699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH4)) = N3.frac (25862840062454535931683191080426625739439404663199) (180948871791242989297733183587659195025753678957893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180948871791242989297733183587659195025753678957893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180948871791242989297733183587659195025753678957893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25862840062454535931683191080426625739439404663199 : Int) * 180948871791242989297733183587659195025753678957893 = (25862840062454535931683191080426625739439404663199 : Int) * 180948871791242989297733183587659195025753678957893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH4)) = q11EdgeS001G038082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F01LogY ^ 2) 3 2 q11EdgeS001G038082F01LogH4 q11EdgeS001G038082F01LogH3 q11EdgeS001G038082F01LogH4_exact hBridge32
theorem q11EdgeS001G038082F01LogH2_exact : hsum (q11EdgeS001G038082F01LogY ^ 2) 2 4 = q11EdgeS001G038082F01LogH2 := by
  have hBridge1 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt2 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge6 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge8 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F01LogH2 = N3.frac (832549872295517756856218256210224706782780136817902030053447135463802119008) (4160827545927448408837203322720360121637711531472631236544489256591816289065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F01LogH3 = N3.frac (25862840062454535931683191080426625739439404663199) (180948871791242989297733183587659195025753678957893) := rfl
  have hInt19 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180948871791242989297733183587659195025753678957893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (832165509185489681767440664544072024327542306294526247308897851318363257813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2972319428955991962961 : Int) * (25862840062454535931683191080426625739439404663199 : Int) * (832165509185489681767440664544072024327542306294526247308897851318363257813 : Int) = (76872622005615017755518333230536491047566104675156548909856829087772239 : Int) * 4598898578077579845039441 * 180948871791242989297733183587659195025753678957893 := rfl
  have hBridge23 : ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH3) = N3.frac (76872622005615017755518333230536491047566104675156548909856829087772239) (832165509185489681767440664544072024327542306294526247308897851318363257813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (832165509185489681767440664544072024327542306294526247308897851318363257813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4160827545927448408837203322720360121637711531472631236544489256591816289065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 832165509185489681767440664544072024327542306294526247308897851318363257813 + (76872622005615017755518333230536491047566104675156548909856829087772239 : Int) * 5) * (4160827545927448408837203322720360121637711531472631236544489256591816289065 : Int) = (832549872295517756856218256210224706782780136817902030053447135463802119008 : Int) * 5 * 832165509185489681767440664544072024327542306294526247308897851318363257813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH3)) = N3.frac (832549872295517756856218256210224706782780136817902030053447135463802119008) (4160827545927448408837203322720360121637711531472631236544489256591816289065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4160827545927448408837203322720360121637711531472631236544489256591816289065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4160827545927448408837203322720360121637711531472631236544489256591816289065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (832549872295517756856218256210224706782780136817902030053447135463802119008 : Int) * 4160827545927448408837203322720360121637711531472631236544489256591816289065 = (832549872295517756856218256210224706782780136817902030053447135463802119008 : Int) * 4160827545927448408837203322720360121637711531472631236544489256591816289065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH3)) = q11EdgeS001G038082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F01LogY ^ 2) 2 3 q11EdgeS001G038082F01LogH3 q11EdgeS001G038082F01LogH2 q11EdgeS001G038082F01LogH3_exact hBridge32
theorem q11EdgeS001G038082F01LogH1_exact : hsum (q11EdgeS001G038082F01LogY ^ 2) 1 5 = q11EdgeS001G038082F01LogH1 := by
  have hBridge1 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt2 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge6 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge8 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F01LogH1 = N3.frac (6380882565691588308978923447082850944072095266621277375598393130263184228221643391256793502977400243) (19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F01LogH2 = N3.frac (832549872295517756856218256210224706782780136817902030053447135463802119008) (4160827545927448408837203322720360121637711531472631236544489256591816289065) := rfl
  have hInt19 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4160827545927448408837203322720360121637711531472631236544489256591816289065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2972319428955991962961 : Int) * (832549872295517756856218256210224706782780136817902030053447135463802119008 : Int) * (19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 : Int) = (2474604160998797372701439617000740155209517922632518936157927109026588571851729152334929250062688 : Int) * 4598898578077579845039441 * 4160827545927448408837203322720360121637711531472631236544489256591816289065 := rfl
  have hBridge23 : ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH2) = N3.frac (2474604160998797372701439617000740155209517922632518936157927109026588571851729152334929250062688) (19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 + (2474604160998797372701439617000740155209517922632518936157927109026588571851729152334929250062688 : Int) * 3) * (19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 : Int) = (6380882565691588308978923447082850944072095266621277375598393130263184228221643391256793502977400243 : Int) * 3 * 19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH2)) = N3.frac (6380882565691588308978923447082850944072095266621277375598393130263184228221643391256793502977400243) (19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6380882565691588308978923447082850944072095266621277375598393130263184228221643391256793502977400243 : Int) * 19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 = (6380882565691588308978923447082850944072095266621277375598393130263184228221643391256793502977400243 : Int) * 19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH2)) = q11EdgeS001G038082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F01LogY ^ 2) 1 4 q11EdgeS001G038082F01LogH2 q11EdgeS001G038082F01LogH1 q11EdgeS001G038082F01LogH2_exact hBridge32
theorem q11EdgeS001G038082F01LogH0_exact : hsum (q11EdgeS001G038082F01LogY ^ 2) 0 6 = q11EdgeS001G038082F01LogH0 := by
  have hBridge1 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt2 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge6 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge8 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F01LogH0 = N3.frac (88019919935269119795680701159244620542363726124541511424013518466421700643502648772263760892550710450510678798418202814919788) (88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F01LogH1 = N3.frac (6380882565691588308978923447082850944072095266621277375598393130263184228221643391256793502977400243) (19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665) := rfl
  have hInt19 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2972319428955991962961 : Int) * (6380882565691588308978923447082850944072095266621277375598393130263184228221643391256793502977400243 : Int) * (88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 : Int) = (18966021223891666636354844544315727394446913476868917042309428647130563565284055406808357345676817552938817260326128399523 : Int) * 4598898578077579845039441 * 19135223884591768534818666022397550611750657246095934569986705609462472918949374986313375721182012665 := rfl
  have hBridge23 : ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH1) = N3.frac (18966021223891666636354844544315727394446913476868917042309428647130563565284055406808357345676817552938817260326128399523) (88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 + (18966021223891666636354844544315727394446913476868917042309428647130563565284055406808357345676817552938817260326128399523 : Int) * 1) * (88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 : Int) = (88019919935269119795680701159244620542363726124541511424013518466421700643502648772263760892550710450510678798418202814919788 : Int) * 1 * 88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH1)) = N3.frac (88019919935269119795680701159244620542363726124541511424013518466421700643502648772263760892550710450510678798418202814919788) (88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88019919935269119795680701159244620542363726124541511424013518466421700643502648772263760892550710450510678798418202814919788 : Int) * 88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 = (88019919935269119795680701159244620542363726124541511424013518466421700643502648772263760892550710450510678798418202814919788 : Int) * 88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082F01LogY ^ 2) * q11EdgeS001G038082F01LogH1)) = q11EdgeS001G038082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F01LogY ^ 2) 0 5 q11EdgeS001G038082F01LogH1 q11EdgeS001G038082F01LogH0 q11EdgeS001G038082F01LogH1_exact hBridge32
theorem q11EdgeS001G038082F01LogP0_exact : (q11EdgeS001G038082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082F01LogP0 := by
  have hBridge1 : q11EdgeS001G038082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082F01LogP1_exact : (q11EdgeS001G038082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082F01LogP1 := by
  have hBridge1 : q11EdgeS001G038082F01LogP1 = N3.frac (2972319428955991962961) (4598898578077579845039441) := rfl
  have hBridge2 : q11EdgeS001G038082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt4 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge8 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge10 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2972319428955991962961 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 1 * 4598898578077579845039441 := rfl
  have hBridge15 : (q11EdgeS001G038082F01LogP0 * (q11EdgeS001G038082F01LogY ^ 2)) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2972319428955991962961 : Int) * 4598898578077579845039441 = (2972319428955991962961 : Int) * 4598898578077579845039441 := rfl
  have hBridge19 : (q11EdgeS001G038082F01LogP0 * (q11EdgeS001G038082F01LogY ^ 2)) = q11EdgeS001G038082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F01LogY ^ 2) 0 q11EdgeS001G038082F01LogP0 q11EdgeS001G038082F01LogP1 q11EdgeS001G038082F01LogP0_exact hBridge19
theorem q11EdgeS001G038082F01LogP2_exact : (q11EdgeS001G038082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082F01LogP2 := by
  have hBridge1 : q11EdgeS001G038082F01LogP2 = N3.frac (8834682787749274153955594045862025995887521) (21149868131443985762072709769986139678334845592481) := rfl
  have hBridge2 : q11EdgeS001G038082F01LogP1 = N3.frac (2972319428955991962961) (4598898578077579845039441) := rfl
  have hBridge3 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt4 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge8 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge10 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge9.trans hBridge8
  have hInt11 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21149868131443985762072709769986139678334845592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2972319428955991962961 : Int) * (2972319428955991962961 : Int) * (21149868131443985762072709769986139678334845592481 : Int) = (8834682787749274153955594045862025995887521 : Int) * 4598898578077579845039441 * 4598898578077579845039441 := rfl
  have hBridge15 : (q11EdgeS001G038082F01LogP1 * (q11EdgeS001G038082F01LogY ^ 2)) = N3.frac (8834682787749274153955594045862025995887521) (21149868131443985762072709769986139678334845592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21149868131443985762072709769986139678334845592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21149868131443985762072709769986139678334845592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8834682787749274153955594045862025995887521 : Int) * 21149868131443985762072709769986139678334845592481 = (8834682787749274153955594045862025995887521 : Int) * 21149868131443985762072709769986139678334845592481 := rfl
  have hBridge19 : (q11EdgeS001G038082F01LogP1 * (q11EdgeS001G038082F01LogY ^ 2)) = q11EdgeS001G038082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F01LogY ^ 2) 1 q11EdgeS001G038082F01LogP1 q11EdgeS001G038082F01LogP2 q11EdgeS001G038082F01LogP1_exact hBridge19
theorem q11EdgeS001G038082F01LogP3_exact : (q11EdgeS001G038082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082F01LogP3 := by
  have hBridge1 : q11EdgeS001G038082F01LogP3 = N3.frac (26259499298690253701098663553339773749748008862234910114154109681) (97266098476226066700090467284372054791530918917542028906234813790458043121) := rfl
  have hBridge2 : q11EdgeS001G038082F01LogP2 = N3.frac (8834682787749274153955594045862025995887521) (21149868131443985762072709769986139678334845592481) := rfl
  have hBridge3 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt4 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge8 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge10 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge9.trans hBridge8
  have hInt11 : (21149868131443985762072709769986139678334845592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97266098476226066700090467284372054791530918917542028906234813790458043121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8834682787749274153955594045862025995887521 : Int) * (2972319428955991962961 : Int) * (97266098476226066700090467284372054791530918917542028906234813790458043121 : Int) = (26259499298690253701098663553339773749748008862234910114154109681 : Int) * 21149868131443985762072709769986139678334845592481 * 4598898578077579845039441 := rfl
  have hBridge15 : (q11EdgeS001G038082F01LogP2 * (q11EdgeS001G038082F01LogY ^ 2)) = N3.frac (26259499298690253701098663553339773749748008862234910114154109681) (97266098476226066700090467284372054791530918917542028906234813790458043121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97266098476226066700090467284372054791530918917542028906234813790458043121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97266098476226066700090467284372054791530918917542028906234813790458043121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26259499298690253701098663553339773749748008862234910114154109681 : Int) * 97266098476226066700090467284372054791530918917542028906234813790458043121 = (26259499298690253701098663553339773749748008862234910114154109681 : Int) * 97266098476226066700090467284372054791530918917542028906234813790458043121 := rfl
  have hBridge19 : (q11EdgeS001G038082F01LogP2 * (q11EdgeS001G038082F01LogY ^ 2)) = q11EdgeS001G038082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F01LogY ^ 2) 2 q11EdgeS001G038082F01LogP2 q11EdgeS001G038082F01LogP3 q11EdgeS001G038082F01LogP2_exact hBridge19
theorem q11EdgeS001G038082F01LogP4_exact : (q11EdgeS001G038082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082F01LogP4 := by
  have hBridge1 : q11EdgeS001G038082F01LogP4 = N3.frac (78051619960153286310952361116459730534191414479954217403443133932410762372004483525441) (447316921977469913800955829095007676638327052506138730207481429831590276027387986693039951923735361) := rfl
  have hBridge2 : q11EdgeS001G038082F01LogP3 = N3.frac (26259499298690253701098663553339773749748008862234910114154109681) (97266098476226066700090467284372054791530918917542028906234813790458043121) := rfl
  have hBridge3 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt4 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge8 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge10 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge9.trans hBridge8
  have hInt11 : (97266098476226066700090467284372054791530918917542028906234813790458043121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (447316921977469913800955829095007676638327052506138730207481429831590276027387986693039951923735361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26259499298690253701098663553339773749748008862234910114154109681 : Int) * (2972319428955991962961 : Int) * (447316921977469913800955829095007676638327052506138730207481429831590276027387986693039951923735361 : Int) = (78051619960153286310952361116459730534191414479954217403443133932410762372004483525441 : Int) * 97266098476226066700090467284372054791530918917542028906234813790458043121 * 4598898578077579845039441 := rfl
  have hBridge15 : (q11EdgeS001G038082F01LogP3 * (q11EdgeS001G038082F01LogY ^ 2)) = N3.frac (78051619960153286310952361116459730534191414479954217403443133932410762372004483525441) (447316921977469913800955829095007676638327052506138730207481429831590276027387986693039951923735361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (447316921977469913800955829095007676638327052506138730207481429831590276027387986693039951923735361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (447316921977469913800955829095007676638327052506138730207481429831590276027387986693039951923735361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78051619960153286310952361116459730534191414479954217403443133932410762372004483525441 : Int) * 447316921977469913800955829095007676638327052506138730207481429831590276027387986693039951923735361 = (78051619960153286310952361116459730534191414479954217403443133932410762372004483525441 : Int) * 447316921977469913800955829095007676638327052506138730207481429831590276027387986693039951923735361 := rfl
  have hBridge19 : (q11EdgeS001G038082F01LogP3 * (q11EdgeS001G038082F01LogY ^ 2)) = q11EdgeS001G038082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F01LogY ^ 2) 3 q11EdgeS001G038082F01LogP3 q11EdgeS001G038082F01LogP4 q11EdgeS001G038082F01LogP3_exact hBridge19
theorem q11EdgeS001G038082F01LogP5_exact : (q11EdgeS001G038082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082F01LogP5 := by
  have hBridge1 : q11EdgeS001G038082F01LogP5 = N3.frac (231994346469052920138083060911787425583504026849859196394394332361438697962783281504749299285527327173190801) (2057165156432226112107530173590396735934346786752160474188937354129795144725808525848604085238559227783427687871223091373201) := rfl
  have hBridge2 : q11EdgeS001G038082F01LogP4 = N3.frac (78051619960153286310952361116459730534191414479954217403443133932410762372004483525441) (447316921977469913800955829095007676638327052506138730207481429831590276027387986693039951923735361) := rfl
  have hBridge3 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt4 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge8 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge10 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge9.trans hBridge8
  have hInt11 : (447316921977469913800955829095007676638327052506138730207481429831590276027387986693039951923735361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2057165156432226112107530173590396735934346786752160474188937354129795144725808525848604085238559227783427687871223091373201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78051619960153286310952361116459730534191414479954217403443133932410762372004483525441 : Int) * (2972319428955991962961 : Int) * (2057165156432226112107530173590396735934346786752160474188937354129795144725808525848604085238559227783427687871223091373201 : Int) = (231994346469052920138083060911787425583504026849859196394394332361438697962783281504749299285527327173190801 : Int) * 447316921977469913800955829095007676638327052506138730207481429831590276027387986693039951923735361 * 4598898578077579845039441 := rfl
  have hBridge15 : (q11EdgeS001G038082F01LogP4 * (q11EdgeS001G038082F01LogY ^ 2)) = N3.frac (231994346469052920138083060911787425583504026849859196394394332361438697962783281504749299285527327173190801) (2057165156432226112107530173590396735934346786752160474188937354129795144725808525848604085238559227783427687871223091373201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2057165156432226112107530173590396735934346786752160474188937354129795144725808525848604085238559227783427687871223091373201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2057165156432226112107530173590396735934346786752160474188937354129795144725808525848604085238559227783427687871223091373201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231994346469052920138083060911787425583504026849859196394394332361438697962783281504749299285527327173190801 : Int) * 2057165156432226112107530173590396735934346786752160474188937354129795144725808525848604085238559227783427687871223091373201 = (231994346469052920138083060911787425583504026849859196394394332361438697962783281504749299285527327173190801 : Int) * 2057165156432226112107530173590396735934346786752160474188937354129795144725808525848604085238559227783427687871223091373201 := rfl
  have hBridge19 : (q11EdgeS001G038082F01LogP4 * (q11EdgeS001G038082F01LogY ^ 2)) = q11EdgeS001G038082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F01LogY ^ 2) 4 q11EdgeS001G038082F01LogP4 q11EdgeS001G038082F01LogP5 q11EdgeS001G038082F01LogP4_exact hBridge19
theorem q11EdgeS001G038082F01LogP6_exact : (q11EdgeS001G038082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082F01LogP6 := by
  have hBridge1 : q11EdgeS001G038082F01LogP6 = N3.frac (689561303417913925963360964987208351840676246768800853956370766758528411316709595977668597544517722249947882885488177061777921761) (9460693912786906774402338604134066947631908108792251434729776935857593540421410524819235614126744635889152692357447750133742185034660680680695420641) := rfl
  have hBridge2 : q11EdgeS001G038082F01LogP5 = N3.frac (231994346469052920138083060911787425583504026849859196394394332361438697962783281504749299285527327173190801) (2057165156432226112107530173590396735934346786752160474188937354129795144725808525848604085238559227783427687871223091373201) := rfl
  have hBridge3 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hInt4 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge8 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge10 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge9.trans hBridge8
  have hInt11 : (2057165156432226112107530173590396735934346786752160474188937354129795144725808525848604085238559227783427687871223091373201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9460693912786906774402338604134066947631908108792251434729776935857593540421410524819235614126744635889152692357447750133742185034660680680695420641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231994346469052920138083060911787425583504026849859196394394332361438697962783281504749299285527327173190801 : Int) * (2972319428955991962961 : Int) * (9460693912786906774402338604134066947631908108792251434729776935857593540421410524819235614126744635889152692357447750133742185034660680680695420641 : Int) = (689561303417913925963360964987208351840676246768800853956370766758528411316709595977668597544517722249947882885488177061777921761 : Int) * 2057165156432226112107530173590396735934346786752160474188937354129795144725808525848604085238559227783427687871223091373201 * 4598898578077579845039441 := rfl
  have hBridge15 : (q11EdgeS001G038082F01LogP5 * (q11EdgeS001G038082F01LogY ^ 2)) = N3.frac (689561303417913925963360964987208351840676246768800853956370766758528411316709595977668597544517722249947882885488177061777921761) (9460693912786906774402338604134066947631908108792251434729776935857593540421410524819235614126744635889152692357447750133742185034660680680695420641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9460693912786906774402338604134066947631908108792251434729776935857593540421410524819235614126744635889152692357447750133742185034660680680695420641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9460693912786906774402338604134066947631908108792251434729776935857593540421410524819235614126744635889152692357447750133742185034660680680695420641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (689561303417913925963360964987208351840676246768800853956370766758528411316709595977668597544517722249947882885488177061777921761 : Int) * 9460693912786906774402338604134066947631908108792251434729776935857593540421410524819235614126744635889152692357447750133742185034660680680695420641 = (689561303417913925963360964987208351840676246768800853956370766758528411316709595977668597544517722249947882885488177061777921761 : Int) * 9460693912786906774402338604134066947631908108792251434729776935857593540421410524819235614126744635889152692357447750133742185034660680680695420641 := rfl
  have hBridge19 : (q11EdgeS001G038082F01LogP5 * (q11EdgeS001G038082F01LogY ^ 2)) = q11EdgeS001G038082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F01LogY ^ 2) 5 q11EdgeS001G038082F01LogP5 q11EdgeS001G038082F01LogP6 q11EdgeS001G038082F01LogP5_exact hBridge19
def q11EdgeS001G038082F01LogPositive : QI := ⟨((1496288245579 : Rat) / 549755813888), ((374072061395 : Rat) / 137438953472)⟩
theorem q11EdgeS001G038082F01LogPositive_exact : logPos q11EdgeS001G038082F01LogArgument q11EdgeS001G038082F01LogK = q11EdgeS001G038082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082F01LogArgument q11EdgeS001G038082F01LogK q11EdgeS001G038082F01LogDown q11EdgeS001G038082F01LogUp q11EdgeS001G038082F01LogY q11EdgeS001G038082F01LogH0 q11EdgeS001G038082F01LogP6 q11EdgeS001G038082F01LogPositive
    q11EdgeS001G038082F01LogDown_exact q11EdgeS001G038082F01LogUp_exact q11EdgeS001G038082F01LogY_exact q11EdgeS001G038082F01LogH0_exact q11EdgeS001G038082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F01LogDown = N3.frac (1044992645495) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082F01LogUp = N3.frac (130624080687) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G038082F01LogY = N3.frac (-54518982281) (2144504273271) := rfl
  have hBridge7 : q11EdgeS001G038082F01LogH0 = N3.frac (88019919935269119795680701159244620542363726124541511424013518466421700643502648772263760892550710450510678798418202814919788) (88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265) := rfl
  have hBridge8 : q11EdgeS001G038082F01LogP6 = N3.frac (689561303417913925963360964987208351840676246768800853956370766758528411316709595977668597544517722249947882885488177061777921761) (9460693912786906774402338604134066947631908108792251434729776935857593540421410524819235614126744635889152692357447750133742185034660680680695420641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1044992645495 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044992645494 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2144504273271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144504273270 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54518982281 : Int) * 1 < (0 : Int) * 2144504273271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54518982280 rfl
  have hBridge16 : q11EdgeS001G038082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G038082F01LogY) = N3.frac (54518982281) (2144504273271) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54518982281) (2144504273271))
  have hInt18 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54518982281 : Int) * (88019919935269119795680701159244620542363726124541511424013518466421700643502648772263760892550710450510678798418202814919788 : Int) * (188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815 : Int) = (-4798756455325975809107182486834513626693696594441015460574752091175310990857007206191614384359392927945353224812244370094476244408276428 : Int) * 2144504273271 * 88000953914045228129044346314700304814969279211064642506971209037774570079937364716856952535205033632957739981157876686520265 := rfl
  have hBridge22 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogH0) = N3.frac (-4798756455325975809107182486834513626693696594441015460574752091175310990857007206191614384359392927945353224812244370094476244408276428) (188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4798756455325975809107182486834513626693696594441015460574752091175310990857007206191614384359392927945353224812244370094476244408276428 : Int) * (188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815 : Int) = (-9597512910651951618214364973669027253387393188882030921149504182350621981714014412383228768718785855890706449624488740188952488816552856 : Int) * 1 * 188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogH0)) = N3.frac (-9597512910651951618214364973669027253387393188882030921149504182350621981714014412383228768718785855890706449624488740188952488816552856) (188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9460693912786906774402338604134066947631908108792251434729776935857593540421410524819235614126744635889152692357447750133742185034660680680695420641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20288498524080458966523713893621395795785026313256579168551087378095225816548320940616225579314595886672464899435961523164914777573430614969232922640625357986711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54518982281 : Int) * (689561303417913925963360964987208351840676246768800853956370766758528411316709595977668597544517722249947882885488177061777921761 : Int) * (20288498524080458966523713893621395795785026313256579168551087378095225816548320940616225579314595886672464899435961523164914777573430614969232922640625357986711 : Int) = (37594180482704514067579622305344673525657042032645837260465046579974594262210770342329183141219681808035388080207393077266061158844963316841 : Int) * 2144504273271 * 9460693912786906774402338604134066947631908108792251434729776935857593540421410524819235614126744635889152692357447750133742185034660680680695420641 := rfl
  have hBridge32 : ((-q11EdgeS001G038082F01LogY) * q11EdgeS001G038082F01LogP6) = N3.frac (37594180482704514067579622305344673525657042032645837260465046579974594262210770342329183141219681808035388080207393077266061158844963316841) (20288498524080458966523713893621395795785026313256579168551087378095225816548320940616225579314595886672464899435961523164914777573430614969232922640625357986711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2144504273271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54518982281 : Int) * (-54518982281 : Int) * (4598898578077579845039441 : Int) = (2972319428955991962961 : Int) * 2144504273271 * 2144504273271 := rfl
  have hBridge37 : (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) = N3.frac (2972319428955991962961) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G038082F01LogY ^ 2) = (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogY) := pow_two q11EdgeS001G038082F01LogY
  have hBridge39 : (q11EdgeS001G038082F01LogY ^ 2) = N3.frac (2972319428955991962961) (4598898578077579845039441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4598898578077579845039441 - (2972319428955991962961 : Int) * 1) * (4598898578077579845039441 : Int) = (4595926258648623853076480 : Int) * 1 * 4598898578077579845039441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G038082F01LogY ^ 2)) = N3.frac (4595926258648623853076480) (4598898578077579845039441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20288498524080458966523713893621395795785026313256579168551087378095225816548320940616225579314595886672464899435961523164914777573430614969232922640625357986711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4598898578077579845039441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20275385841266593260166279362902604576593987809769959475751885139919034494686924874177932828873442783299498941007119902187657257869060571871425286737741563822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4595926258648623853076480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (37594180482704514067579622305344673525657042032645837260465046579974594262210770342329183141219681808035388080207393077266061158844963316841 : Int) * 4598898578077579845039441 * (20275385841266593260166279362902604576593987809769959475751885139919034494686924874177932828873442783299498941007119902187657257869060571871425286737741563822080 : Int) = (37594180482704514067579622305344673525657042032645837260465046579974594262210770342329183141219681808035388080207393077266061158844963316841 : Int) * 20288498524080458966523713893621395795785026313256579168551087378095225816548320940616225579314595886672464899435961523164914777573430614969232922640625357986711 * (4595926258648623853076480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G038082F01LogY) * q11EdgeS001G038082F01LogP6) / ((1 : Rat) - (q11EdgeS001G038082F01LogY ^ 2))) = N3.frac (37594180482704514067579622305344673525657042032645837260465046579974594262210770342329183141219681808035388080207393077266061158844963316841) (20275385841266593260166279362902604576593987809769959475751885139919034494686924874177932828873442783299498941007119902187657257869060571871425286737741563822080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20275385841266593260166279362902604576593987809769959475751885139919034494686924874177932828873442783299498941007119902187657257869060571871425286737741563822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10137692920633296630083139681451302288296993904884979737875942569959517247343462437088966414436721391649749470503559951093828628934530285935712643368870781911040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (37594180482704514067579622305344673525657042032645837260465046579974594262210770342329183141219681808035388080207393077266061158844963316841 : Int) * (10137692920633296630083139681451302288296993904884979737875942569959517247343462437088966414436721391649749470503559951093828628934530285935712643368870781911040 : Int) = (37594180482704514067579622305344673525657042032645837260465046579974594262210770342329183141219681808035388080207393077266061158844963316841 : Int) * 1 * 20275385841266593260166279362902604576593987809769959475751885139919034494686924874177932828873442783299498941007119902187657257869060571871425286737741563822080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G038082F01LogY) * q11EdgeS001G038082F01LogP6) / ((1 : Rat) - (q11EdgeS001G038082F01LogY ^ 2)))) = N3.frac (37594180482704514067579622305344673525657042032645837260465046579974594262210770342329183141219681808035388080207393077266061158844963316841) (10137692920633296630083139681451302288296993904884979737875942569959517247343462437088966414436721391649749470503559951093828628934530285935712643368870781911040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G038082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G038082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G038082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G038082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((130624080687 : Int) * 1099511627776 - (1044992645495 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G038082F01LogUp - q11EdgeS001G038082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044992645495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1044992645495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1044992645495 : Int) = (1 : Int) * 1099511627776 * (1044992645495 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G038082F01LogUp - q11EdgeS001G038082F01LogDown) / q11EdgeS001G038082F01LogDown) = N3.frac (1) (1044992645495) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10137692920633296630083139681451302288296993904884979737875942569959517247343462437088966414436721391649749470503559951093828628934530285935712643368870781911040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (780602354888763840516401755471750276198868530676143439816447577886882828045446607655850413911627547157030709228774116234224804427958832017049873539403050207150080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9597512910651951618214364973669027253387393188882030921149504182350621981714014412383228768718785855890706449624488740188952488816552856 : Int) * 10137692920633296630083139681451302288296993904884979737875942569959517247343462437088966414436721391649749470503559951093828628934530285935712643368870781911040 - (37594180482704514067579622305344673525657042032645837260465046579974594262210770342329183141219681808035388080207393077266061158844963316841 : Int) * 188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815) * (780602354888763840516401755471750276198868530676143439816447577886882828045446607655850413911627547157030709228774116234224804427958832017049873539403050207150080 : Int) = (-39698515443406039333534542096105315326885731113505802407390551410989314309588949998607126696745464276955043359278354291847813611731150910453054981414469892780949 : Int) * 188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815 * 10137692920633296630083139681451302288296993904884979737875942569959517247343462437088966414436721391649749470503559951093828628934530285935712643368870781911040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082F01LogY) * q11EdgeS001G038082F01LogP6) / ((1 : Rat) - (q11EdgeS001G038082F01LogY ^ 2))))) = N3.frac (-39698515443406039333534542096105315326885731113505802407390551410989314309588949998607126696745464276955043359278354291847813611731150910453054981414469892780949) (780602354888763840516401755471750276198868530676143439816447577886882828045446607655850413911627547157030709228774116234224804427958832017049873539403050207150080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G038082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (780602354888763840516401755471750276198868530676143439816447577886882828045446607655850413911627547157030709228774116234224804427958832017049873539403050207150080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (74444041718365081836357284114050891513716557567228645307202108181656153492493305936417619124567751613333769724728976844236832087322123719887721399250321408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39698515443406039333534542096105315326885731113505802407390551410989314309588949998607126696745464276955043359278354291847813611731150910453054981414469892780949 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 780602354888763840516401755471750276198868530676143439816447577886882828045446607655850413911627547157030709228774116234224804427958832017049873539403050207150080) * (74444041718365081836357284114050891513716557567228645307202108181656153492493305936417619124567751613333769724728976844236832087322123719887721399250321408000000000000000000000 : Int) = (202616765048503489321272924927850634312002788413721663672325139238613631957382126851310329167289428146739158867801469466346767130558822937640490683504159286434562083622221943419 : Int) * 780602354888763840516401755471750276198868530676143439816447577886882828045446607655850413911627547157030709228774116234224804427958832017049873539403050207150080 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082F01LogY) * q11EdgeS001G038082F01LogP6) / ((1 : Rat) - (q11EdgeS001G038082F01LogY ^ 2))))) + ((q11EdgeS001G038082F01LogK : Rat) * L2.lo)) = N3.frac (202616765048503489321272924927850634312002788413721663672325139238613631957382126851310329167289428146739158867801469466346767130558822937640490683504159286434562083622221943419) (74444041718365081836357284114050891513716557567228645307202108181656153492493305936417619124567751613333769724728976844236832087322123719887721399250321408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10137692920633296630083139681451302288296993904884979737875942569959517247343462437088966414436721391649749470503559951093828628934530285935712643368870781911040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (156120470977752768103280351094350055239773706135228687963289515577376565609089321531170082782325509431406141845754823246844960885591766403409974707880610041430016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9597512910651951618214364973669027253387393188882030921149504182350621981714014412383228768718785855890706449624488740188952488816552856 : Int) * 10137692920633296630083139681451302288296993904884979737875942569959517247343462437088966414436721391649749470503559951093828628934530285935712643368870781911040 + (37594180482704514067579622305344673525657042032645837260465046579974594262210770342329183141219681808035388080207393077266061158844963316841 : Int) * 188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815) * (156120470977752768103280351094350055239773706135228687963289515577376565609089321531170082782325509431406141845754823246844960885591766403409974707880610041430016 : Int) = (-7939703088681207865549007660353764032095693855696544536887873387592371074295466565058207836073001128847269831106104658682072769475842475310816312590469108397487 : Int) * 188718421720594324948701652901337624241387876236714869401615708188872981596400538699322195679773611694027151132547553576743574375639336815 * 10137692920633296630083139681451302288296993904884979737875942569959517247343462437088966414436721391649749470503559951093828628934530285935712643368870781911040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F01LogY) * q11EdgeS001G038082F01LogP6) / ((1 : Rat) - (q11EdgeS001G038082F01LogY ^ 2))))) = N3.frac (-7939703088681207865549007660353764032095693855696544536887873387592371074295466565058207836073001128847269831106104658682072769475842475310816312590469108397487) (156120470977752768103280351094350055239773706135228687963289515577376565609089321531170082782325509431406141845754823246844960885591766403409974707880610041430016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (156120470977752768103280351094350055239773706135228687963289515577376565609089321531170082782325509431406141845754823246844960885591766403409974707880610041430016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044992645495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (780602354888763840516401755471750276198868530676143439816447577886882828045446607655850413911627547157030709228774116234224804427958832017049873539403050207150080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7939703088681207865549007660353764032095693855696544536887873387592371074295466565058207836073001128847269831106104658682072769475842475310816312590469108397487 : Int) * 1044992645495 + (1 : Int) * 156120470977752768103280351094350055239773706135228687963289515577376565609089321531170082782325509431406141845754823246844960885591766403409974707880610041430016) * (780602354888763840516401755471750276198868530676143439816447577886882828045446607655850413911627547157030709228774116234224804427958832017049873539403050207150080 : Int) = (-39698515442659046171138656418577438728992875934796079009017847755419861898854761343845565729841015539117233752452190062935809486138401542317293734584577557843051 : Int) * 156120470977752768103280351094350055239773706135228687963289515577376565609089321531170082782325509431406141845754823246844960885591766403409974707880610041430016 * 1044992645495 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F01LogY) * q11EdgeS001G038082F01LogP6) / ((1 : Rat) - (q11EdgeS001G038082F01LogY ^ 2))))) + ((q11EdgeS001G038082F01LogUp - q11EdgeS001G038082F01LogDown) / q11EdgeS001G038082F01LogDown)) = N3.frac (-39698515442659046171138656418577438728992875934796079009017847755419861898854761343845565729841015539117233752452190062935809486138401542317293734584577557843051) (780602354888763840516401755471750276198868530676143439816447577886882828045446607655850413911627547157030709228774116234224804427958832017049873539403050207150080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G038082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (780602354888763840516401755471750276198868530676143439816447577886882828045446607655850413911627547157030709228774116234224804427958832017049873539403050207150080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (74444041718365081836357284114050891513716557567228645307202108181656153492493305936417619124567751613333769724728976844236832087322123719887721399250321408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39698515442659046171138656418577438728992875934796079009017847755419861898854761343845565729841015539117233752452190062935809486138401542317293734584577557843051 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 780602354888763840516401755471750276198868530676143439816447577886882828045446607655850413911627547157030709228774116234224804427958832017049873539403050207150080) * (74444041718365081836357284114050891513716557567228645307202108181656153492493305936417619124567751613333769724728976844236832087322123719887721399250321408000000000000000000000 : Int) = (202616765048574728140921505011419486923540575107351569802464316349121027336448592130537499375179579663506776213847218598268547427123673347441273885154943556054131623088852135301 : Int) * 780602354888763840516401755471750276198868530676143439816447577886882828045446607655850413911627547157030709228774116234224804427958832017049873539403050207150080 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F01LogY) * q11EdgeS001G038082F01LogP6) / ((1 : Rat) - (q11EdgeS001G038082F01LogY ^ 2))))) + ((q11EdgeS001G038082F01LogUp - q11EdgeS001G038082F01LogDown) / q11EdgeS001G038082F01LogDown)) + ((q11EdgeS001G038082F01LogK : Rat) * L2.hi)) = N3.frac (202616765048574728140921505011419486923540575107351569802464316349121027336448592130537499375179579663506776213847218598268547427123673347441273885154943556054131623088852135301) (74444041718365081836357284114050891513716557567228645307202108181656153492493305936417619124567751613333769724728976844236832087322123719887721399250321408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (74444041718365081836357284114050891513716557567228645307202108181656153492493305936417619124567751613333769724728976844236832087322123719887721399250321408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2992576491158 : Int) * 74444041718365081836357284114050891513716557567228645307202108181656153492493305936417619124567751613333769724728976844236832087322123719887721399250321408000000000000000000000 ≤ (202616765048503489321272924927850634312002788413721663672325139238613631957382126851310329167289428146739158867801469466346767130558822937640490683504159286434562083622221943419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22669686173026665316786677824688671118207294820391838373028267179910781925087452921331918865697383679245820294005097571878062557302285410624157837681881405199479254570860806144 rfl
  have hInt115 : (202616765048503489321272924927850634312002788413721663672325139238613631957382126851310329167289428146739158867801469466346767130558822937640490683504159286434562083622221943419 : Int) * 1099511627776 < ((2992576491158 : Int)+1) * 74444041718365081836357284114050891513716557567228645307202108181656153492493305936417619124567751613333769724728976844236832087322123719887721399250321408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51774355545338416519570606289362220395509262746836806934173841001745371567405853015085700258870367934087949430723879272358769530019838309263563561568440002800520745429139193855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082F01LogY) * q11EdgeS001G038082F01LogP6) / ((1 : Rat) - (q11EdgeS001G038082F01LogY ^ 2))))) + ((q11EdgeS001G038082F01LogK : Rat) * L2.lo))) = N3.frac (2992576491158) 1099511627776 := root129_rdn_cert (2992576491158 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (74444041718365081836357284114050891513716557567228645307202108181656153492493305936417619124567751613333769724728976844236832087322123719887721399250321408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2992576491160 : Int)-1) * 74444041718365081836357284114050891513716557567228645307202108181656153492493305936417619124567751613333769724728976844236832087322123719887721399250321408000000000000000000000 < (202616765048574728140921505011419486923540575107351569802464316349121027336448592130537499375179579663506776213847218598268547427123673347441273885154943556054131623088852135301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26553555007312763452312639995178225649781836516570711268972685521644422890246421548427112541567938141766755573931737711503925695979963617467099034859728600580716364175901720575 rfl
  have hInt119 : (202616765048574728140921505011419486923540575107351569802464316349121027336448592130537499375179579663506776213847218598268547427123673347441273885154943556054131623088852135301 : Int) * 1099511627776 ≤ (2992576491160 : Int) * 74444041718365081836357284114050891513716557567228645307202108181656153492493305936417619124567751613333769724728976844236832087322123719887721399250321408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47890486711052318384044644118872665863934721050657934038229422660011730602246884387990506582999813471567014150797239132732906391342160102420622364390592807419283635824098279424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F01LogY) * q11EdgeS001G038082F01LogP6) / ((1 : Rat) - (q11EdgeS001G038082F01LogY ^ 2))))) + ((q11EdgeS001G038082F01LogUp - q11EdgeS001G038082F01LogDown) / q11EdgeS001G038082F01LogDown)) + ((q11EdgeS001G038082F01LogK : Rat) * L2.hi))) = N3.frac (2992576491160) 1099511627776 := root129_rup_cert (2992576491160 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G038082F01LogPositive.lo = N3.frac (1496288245579) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G038082F01LogPositive.hi = N3.frac (374072061395) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2992576491158 : Int) * 549755813888 = (1496288245579 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082F01LogY) * q11EdgeS001G038082F01LogP6) / ((1 : Rat) - (q11EdgeS001G038082F01LogY ^ 2))))) + ((q11EdgeS001G038082F01LogK : Rat) * L2.lo))) = q11EdgeS001G038082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2992576491160 : Int) * 137438953472 = (374072061395 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G038082F01LogY * q11EdgeS001G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F01LogY) * q11EdgeS001G038082F01LogP6) / ((1 : Rat) - (q11EdgeS001G038082F01LogY ^ 2))))) + ((q11EdgeS001G038082F01LogUp - q11EdgeS001G038082F01LogDown) / q11EdgeS001G038082F01LogDown)) + ((q11EdgeS001G038082F01LogK : Rat) * L2.hi))) = q11EdgeS001G038082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G038082F01LogValue : QI := ⟨((1496288245579 : Rat) / 549755813888), ((374072061395 : Rat) / 137438953472)⟩
theorem q11EdgeS001G038082F01LogValue_exact : logI q11EdgeS001G038082F01LogArgument = q11EdgeS001G038082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082F01LogArgument q11EdgeS001G038082F01LogK q11EdgeS001G038082F01LogPositive q11EdgeS001G038082F01LogValue q11EdgeS001G038082F01LogK_exact q11EdgeS001G038082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F01LogArgument = N3.frac (23933379991962827901011687831409040572835481) (1573876482921484851173882678244162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt7 : (0 : Int) * 1573876482921484851173882678244162025000000 < (23933379991962827901011687831409040572835481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23933379991962827901011687831409040572835480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082F01LogPositive.lo = N3.frac (1496288245579) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G038082F01LogPositive.hi = N3.frac (374072061395) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G038082F01LogValue.lo = N3.frac (1496288245579) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G038082F01LogValue.hi = N3.frac (374072061395) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1496288245579 : Int) * 549755813888 = (1496288245579 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G038082F01LogPositive.lo = q11EdgeS001G038082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (374072061395 : Int) * 137438953472 = (374072061395 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G038082F01LogPositive.hi = q11EdgeS001G038082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082F01AtanMagnitude : Rat := ((4889131250569016975941 : Rat) / 172556097175000000000)
def q11EdgeS001G038082F01AtanReduced : Rat := ((172556097175000000000 : Rat) / 4889131250569016975941)
def q11EdgeS001G038082F01AtanRatio : Rat := ((172556097175000000000 : Rat) / 4889131250569016975941)
def q11EdgeS001G038082F01AtanDown : Rat := ((9701490181 : Rat) / 274877906944)
def q11EdgeS001G038082F01AtanUp : Rat := ((38805960725 : Rat) / 1099511627776)
def q11EdgeS001G038082F01AtanIndex : Nat := 0
theorem q11EdgeS001G038082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082F01AtanArgument = q11EdgeS001G038082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082F01AtanArgument = N3.frac (4889131250569016975941) (172556097175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (0 : Int) * 172556097175000000000 ≤ (4889131250569016975941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4889131250569016975941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082F01AtanMagnitude = N3.frac (4889131250569016975941) (172556097175000000000) := rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4889131250569016975941 : Int) * 172556097175000000000 = (4889131250569016975941 : Int) * 172556097175000000000 := rfl
  have hBridge11 : q11EdgeS001G038082F01AtanArgument = q11EdgeS001G038082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082F01AtanMagnitude = q11EdgeS001G038082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G038082F01AtanMagnitude = N3.frac (4889131250569016975941) (172556097175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (1 : Int) * 172556097175000000000 < (4889131250569016975941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4716575153394016975940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4889131250569016975941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4889131250569016975941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 172556097175000000000 * (4889131250569016975941 : Int) = (172556097175000000000 : Int) * 1 * (4889131250569016975941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082F01AtanMagnitude) = N3.frac (172556097175000000000) (4889131250569016975941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082F01AtanReduced = N3.frac (172556097175000000000) (4889131250569016975941) := rfl
  have hInt14 : (4889131250569016975941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4889131250569016975941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (172556097175000000000 : Int) * 4889131250569016975941 = (172556097175000000000 : Int) * 4889131250569016975941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082F01AtanMagnitude) = q11EdgeS001G038082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082F01AtanIndex_exact : atIdx q11EdgeS001G038082F01AtanReduced = q11EdgeS001G038082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G038082F01AtanReduced = N3.frac (172556097175000000000) (4889131250569016975941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4889131250569016975941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4889131250569016975940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (172556097175000000000 : Int) * 8 < (1 : Int) * 4889131250569016975941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3508682473169016975940 rfl
  have hBridge13 : q11EdgeS001G038082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082F01AtanIndex]
theorem q11EdgeS001G038082F01AtanRatio_exact : (q11EdgeS001G038082F01AtanReduced - (q11EdgeS001G038082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082F01AtanReduced * ((q11EdgeS001G038082F01AtanIndex : Rat) / 4)) = q11EdgeS001G038082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G038082F01AtanReduced = N3.frac (172556097175000000000) (4889131250569016975941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4889131250569016975941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4889131250569016975941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((172556097175000000000 : Int) * 1 - (0 : Int) * 4889131250569016975941) * (4889131250569016975941 : Int) = (172556097175000000000 : Int) * 4889131250569016975941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082F01AtanReduced - ((q11EdgeS001G038082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (172556097175000000000) (4889131250569016975941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4889131250569016975941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172556097175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4889131250569016975941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082F01AtanReduced * ((q11EdgeS001G038082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082F01AtanReduced * ((q11EdgeS001G038082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4889131250569016975941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4889131250569016975941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (172556097175000000000 : Int) * 1 * (4889131250569016975941 : Int) = (172556097175000000000 : Int) * 4889131250569016975941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082F01AtanReduced - ((q11EdgeS001G038082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082F01AtanReduced * ((q11EdgeS001G038082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (172556097175000000000) (4889131250569016975941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082F01AtanRatio = N3.frac (172556097175000000000) (4889131250569016975941) := rfl
  have hInt35 : (4889131250569016975941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4889131250569016975941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (172556097175000000000 : Int) * 4889131250569016975941 = (172556097175000000000 : Int) * 4889131250569016975941 := rfl
  have hBridge38 : ((q11EdgeS001G038082F01AtanReduced - ((q11EdgeS001G038082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082F01AtanReduced * ((q11EdgeS001G038082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082F01AtanDown_exact : rdn q11EdgeS001G038082F01AtanRatio = q11EdgeS001G038082F01AtanDown := by
  have hBridge1 : q11EdgeS001G038082F01AtanRatio = N3.frac (172556097175000000000) (4889131250569016975941) := rfl
  have hInt2 : 0 < (4889131250569016975941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38805960724 : Int) * 4889131250569016975941 ≤ (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3495609713144301058716 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 < ((38805960724 : Int)+1) * 4889131250569016975941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1393521537424715917224 rfl
  have hBridge5 : (rdn q11EdgeS001G038082F01AtanRatio) = N3.frac (38805960724) 1099511627776 := root129_rdn_cert (38805960724 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38805960724 : Int) * 274877906944 = (9701490181 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082F01AtanRatio) = q11EdgeS001G038082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082F01AtanUp_exact : rup q11EdgeS001G038082F01AtanRatio = q11EdgeS001G038082F01AtanUp := by
  have hBridge1 : q11EdgeS001G038082F01AtanRatio = N3.frac (172556097175000000000) (4889131250569016975941) := rfl
  have hInt2 : 0 < (4889131250569016975941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38805960725 : Int)-1) * 4889131250569016975941 < (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3495609713144301058715 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 ≤ (38805960725 : Int) * 4889131250569016975941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1393521537424715917225 rfl
  have hBridge5 : (rup q11EdgeS001G038082F01AtanRatio) = N3.frac (38805960725) 1099511627776 := root129_rup_cert (38805960725 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082F01AtanUp = N3.frac (38805960725) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38805960725 : Int) * 1099511627776 = (38805960725 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082F01AtanRatio) = q11EdgeS001G038082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082F01AtanH0 : Rat := ((8529456560303020335231164830547901581713870732736233568910971189522626956118893374161373443464955885706884230351741853 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G038082F01AtanH1 : Rat := ((37616314707704642366226670211299935119456351685321742017251773606715839910486389490410157743067 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G038082F01AtanH2 : Rat := ((298666170691510655171265859693441087134867048293858696083469883214756333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G038082F01AtanH3 : Rat := ((564643064748027066130032936349556055673065603535 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G038082F01AtanH4 : Rat := ((830289430779469202895647 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G038082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082F01AtanP1 : Rat := ((94118911732039412761 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G038082F01AtanP2 : Rat := ((8858369545623426212171348377469729643121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G038082F01AtanP3 : Rat := ((833740101354317331376521576691796346427458212234730943267081 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G038082F01AtanP4 : Rat := ((78470711006828586568295421819148349543839529958501582728479791066860582022620641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G038082F01AtanP5 : Rat := ((7385577922802073335854129800346514415767667463660695894220691940765852531635826248739838655917399801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G038082F01AtanP6 : Rat := ((695122556606307336421363908073174864860186677921661060175124848893277648317477098976824158447190381165397599046098260561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G038082F01AtanH6_exact : hsum (-q11EdgeS001G038082F01AtanDown ^ 2) 6 0 = q11EdgeS001G038082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge8 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (-94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082F01AtanH5_exact : hsum (-q11EdgeS001G038082F01AtanDown ^ 2) 5 1 = q11EdgeS001G038082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge8 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (-94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-94118911732039412761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH6)) = q11EdgeS001G038082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F01AtanDown ^ 2) 5 0 q11EdgeS001G038082F01AtanH6 q11EdgeS001G038082F01AtanH5 q11EdgeS001G038082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2e537459291e5043 : q11EdgeS001G038082F01AtanH4 = N3.frac (830289430779469202895647) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanH4_exact : hsum (-q11EdgeS001G038082F01AtanDown ^ 2) 4 2 = q11EdgeS001G038082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge8 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (-94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F01AtanH4 = N3.frac (830289430779469202895647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2e537459291e5043
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-94118911732039412761 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-94118911732039412761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH5) = N3.frac (-94118911732039412761) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-94118911732039412761 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830289430779469202895647 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH5)) = N3.frac (830289430779469202895647) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830289430779469202895647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830289430779469202895647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH5)) = q11EdgeS001G038082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F01AtanDown ^ 2) 4 1 q11EdgeS001G038082F01AtanH5 q11EdgeS001G038082F01AtanH4 q11EdgeS001G038082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_05fe1295481a6a3b : q11EdgeS001G038082F01AtanH3 = N3.frac (564643064748027066130032936349556055673065603535) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanH3_exact : hsum (-q11EdgeS001G038082F01AtanDown ^ 2) 3 3 = q11EdgeS001G038082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge8 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (-94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F01AtanH3 = N3.frac (564643064748027066130032936349556055673065603535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_05fe1295481a6a3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F01AtanH4 = N3.frac (830289430779469202895647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2e537459291e5043
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-94118911732039412761 : Int) * (830289430779469202895647 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-78145937647578109864043936063431190643151367 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH4) = N3.frac (-78145937647578109864043936063431190643151367) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-78145937647578109864043936063431190643151367 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564643064748027066130032936349556055673065603535 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH4)) = N3.frac (564643064748027066130032936349556055673065603535) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564643064748027066130032936349556055673065603535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564643064748027066130032936349556055673065603535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH4)) = q11EdgeS001G038082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F01AtanDown ^ 2) 3 2 q11EdgeS001G038082F01AtanH4 q11EdgeS001G038082F01AtanH3 q11EdgeS001G038082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2ceac4ca1310816 : q11EdgeS001G038082F01AtanH2 = N3.frac (298666170691510655171265859693441087134867048293858696083469883214756333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanH2_exact : hsum (-q11EdgeS001G038082F01AtanDown ^ 2) 2 4 = q11EdgeS001G038082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge8 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (-94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F01AtanH2 = N3.frac (298666170691510655171265859693441087134867048293858696083469883214756333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c2ceac4ca1310816
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F01AtanH3 = N3.frac (564643064748027066130032936349556055673065603535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_05fe1295481a6a3b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-94118911732039412761 : Int) * (564643064748027066130032936349556055673065603535 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-53143590771127774400400718286515554884321812654234317401389445710135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH3) = N3.frac (-53143590771127774400400718286515554884321812654234317401389445710135) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-53143590771127774400400718286515554884321812654234317401389445710135 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298666170691510655171265859693441087134867048293858696083469883214756333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH3)) = N3.frac (298666170691510655171265859693441087134867048293858696083469883214756333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298666170691510655171265859693441087134867048293858696083469883214756333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298666170691510655171265859693441087134867048293858696083469883214756333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH3)) = q11EdgeS001G038082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F01AtanDown ^ 2) 2 3 q11EdgeS001G038082F01AtanH3 q11EdgeS001G038082F01AtanH2 q11EdgeS001G038082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bfaca329fa22d7a4 : q11EdgeS001G038082F01AtanH1 = N3.frac (37616314707704642366226670211299935119456351685321742017251773606715839910486389490410157743067) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanH1_exact : hsum (-q11EdgeS001G038082F01AtanDown ^ 2) 1 5 = q11EdgeS001G038082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge8 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (-94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F01AtanH1 = N3.frac (37616314707704642366226670211299935119456351685321742017251773606715839910486389490410157743067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bfaca329fa22d7a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F01AtanH2 = N3.frac (298666170691510655171265859693441087134867048293858696083469883214756333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c2ceac4ca1310816
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-94118911732039412761 : Int) * (298666170691510655171265859693441087134867048293858696083469883214756333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-28110134956660508014206110505373296774784229624759894504101897353126509140072839859025765413 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH2) = N3.frac (-28110134956660508014206110505373296774784229624759894504101897353126509140072839859025765413) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-28110134956660508014206110505373296774784229624759894504101897353126509140072839859025765413 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37616314707704642366226670211299935119456351685321742017251773606715839910486389490410157743067 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH2)) = N3.frac (37616314707704642366226670211299935119456351685321742017251773606715839910486389490410157743067) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37616314707704642366226670211299935119456351685321742017251773606715839910486389490410157743067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37616314707704642366226670211299935119456351685321742017251773606715839910486389490410157743067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH2)) = q11EdgeS001G038082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F01AtanDown ^ 2) 1 4 q11EdgeS001G038082F01AtanH2 q11EdgeS001G038082F01AtanH1 q11EdgeS001G038082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c73b4f2ea9e8448d : q11EdgeS001G038082F01AtanH0 = N3.frac (8529456560303020335231164830547901581713870732736233568910971189522626956118893374161373443464955885706884230351741853) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanH0_exact : hsum (-q11EdgeS001G038082F01AtanDown ^ 2) 0 6 = q11EdgeS001G038082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge8 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (-94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F01AtanH0 = N3.frac (8529456560303020335231164830547901581713870732736233568910971189522626956118893374161373443464955885706884230351741853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c73b4f2ea9e8448d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F01AtanH1 = N3.frac (37616314707704642366226670211299935119456351685321742017251773606715839910486389490410157743067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bfaca329fa22d7a4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-94118911732039412761 : Int) * (37616314707704642366226670211299935119456351685321742017251773606715839910486389490410157743067 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-3540406603659069178014791139449782948710303023939725116581100834337165020971298873028592358558657755301143799077987 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH1) = N3.frac (-3540406603659069178014791139449782948710303023939725116581100834337165020971298873028592358558657755301143799077987) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-3540406603659069178014791139449782948710303023939725116581100834337165020971298873028592358558657755301143799077987 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8529456560303020335231164830547901581713870732736233568910971189522626956118893374161373443464955885706884230351741853 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH1)) = N3.frac (8529456560303020335231164830547901581713870732736233568910971189522626956118893374161373443464955885706884230351741853) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8529456560303020335231164830547901581713870732736233568910971189522626956118893374161373443464955885706884230351741853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8529456560303020335231164830547901581713870732736233568910971189522626956118893374161373443464955885706884230351741853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082F01AtanDown ^ 2)) * q11EdgeS001G038082F01AtanH1)) = q11EdgeS001G038082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F01AtanDown ^ 2) 0 5 q11EdgeS001G038082F01AtanH1 q11EdgeS001G038082F01AtanH0 q11EdgeS001G038082F01AtanH1_exact hBridge33
theorem q11EdgeS001G038082F01AtanP0_exact : (q11EdgeS001G038082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G038082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5737b07e29fa8283 : q11EdgeS001G038082F01AtanP1 = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanP1_exact : (q11EdgeS001G038082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G038082F01AtanP1 = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5737b07e29fa8283
  have hBridge2 : q11EdgeS001G038082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge10 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (94118911732039412761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F01AtanP0 * (q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94118911732039412761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (94118911732039412761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F01AtanP0 * (q11EdgeS001G038082F01AtanDown ^ 2)) = q11EdgeS001G038082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F01AtanDown ^ 2) 0 q11EdgeS001G038082F01AtanP0 q11EdgeS001G038082F01AtanP1 q11EdgeS001G038082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a0691a67877c00bc : q11EdgeS001G038082F01AtanP2 = N3.frac (8858369545623426212171348377469729643121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanP2_exact : (q11EdgeS001G038082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G038082F01AtanP2 = N3.frac (8858369545623426212171348377469729643121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a0691a67877c00bc
  have hBridge2 : q11EdgeS001G038082F01AtanP1 = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5737b07e29fa8283
  have hBridge3 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge10 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94118911732039412761 : Int) * (94118911732039412761 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (8858369545623426212171348377469729643121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F01AtanP1 * (q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (8858369545623426212171348377469729643121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8858369545623426212171348377469729643121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (8858369545623426212171348377469729643121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F01AtanP1 * (q11EdgeS001G038082F01AtanDown ^ 2)) = q11EdgeS001G038082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F01AtanDown ^ 2) 1 q11EdgeS001G038082F01AtanP1 q11EdgeS001G038082F01AtanP2 q11EdgeS001G038082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ea485a52f4888051 : q11EdgeS001G038082F01AtanP3 = N3.frac (833740101354317331376521576691796346427458212234730943267081) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanP3_exact : (q11EdgeS001G038082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G038082F01AtanP3 = N3.frac (833740101354317331376521576691796346427458212234730943267081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ea485a52f4888051
  have hBridge2 : q11EdgeS001G038082F01AtanP2 = N3.frac (8858369545623426212171348377469729643121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a0691a67877c00bc
  have hBridge3 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge10 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8858369545623426212171348377469729643121 : Int) * (94118911732039412761 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (833740101354317331376521576691796346427458212234730943267081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F01AtanP2 * (q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (833740101354317331376521576691796346427458212234730943267081) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (833740101354317331376521576691796346427458212234730943267081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (833740101354317331376521576691796346427458212234730943267081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F01AtanP2 * (q11EdgeS001G038082F01AtanDown ^ 2)) = q11EdgeS001G038082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F01AtanDown ^ 2) 2 q11EdgeS001G038082F01AtanP2 q11EdgeS001G038082F01AtanP3 q11EdgeS001G038082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_73a4ec5915d265bf : q11EdgeS001G038082F01AtanP4 = N3.frac (78470711006828586568295421819148349543839529958501582728479791066860582022620641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanP4_exact : (q11EdgeS001G038082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G038082F01AtanP4 = N3.frac (78470711006828586568295421819148349543839529958501582728479791066860582022620641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_73a4ec5915d265bf
  have hBridge2 : q11EdgeS001G038082F01AtanP3 = N3.frac (833740101354317331376521576691796346427458212234730943267081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ea485a52f4888051
  have hBridge3 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge10 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (833740101354317331376521576691796346427458212234730943267081 : Int) * (94118911732039412761 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (78470711006828586568295421819148349543839529958501582728479791066860582022620641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F01AtanP3 * (q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (78470711006828586568295421819148349543839529958501582728479791066860582022620641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78470711006828586568295421819148349543839529958501582728479791066860582022620641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (78470711006828586568295421819148349543839529958501582728479791066860582022620641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F01AtanP3 * (q11EdgeS001G038082F01AtanDown ^ 2)) = q11EdgeS001G038082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F01AtanDown ^ 2) 3 q11EdgeS001G038082F01AtanP3 q11EdgeS001G038082F01AtanP4 q11EdgeS001G038082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5f2c8f97ab52415c : q11EdgeS001G038082F01AtanP5 = N3.frac (7385577922802073335854129800346514415767667463660695894220691940765852531635826248739838655917399801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanP5_exact : (q11EdgeS001G038082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G038082F01AtanP5 = N3.frac (7385577922802073335854129800346514415767667463660695894220691940765852531635826248739838655917399801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5f2c8f97ab52415c
  have hBridge2 : q11EdgeS001G038082F01AtanP4 = N3.frac (78470711006828586568295421819148349543839529958501582728479791066860582022620641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_73a4ec5915d265bf
  have hBridge3 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge10 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78470711006828586568295421819148349543839529958501582728479791066860582022620641 : Int) * (94118911732039412761 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (7385577922802073335854129800346514415767667463660695894220691940765852531635826248739838655917399801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F01AtanP4 * (q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (7385577922802073335854129800346514415767667463660695894220691940765852531635826248739838655917399801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7385577922802073335854129800346514415767667463660695894220691940765852531635826248739838655917399801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (7385577922802073335854129800346514415767667463660695894220691940765852531635826248739838655917399801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F01AtanP4 * (q11EdgeS001G038082F01AtanDown ^ 2)) = q11EdgeS001G038082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F01AtanDown ^ 2) 4 q11EdgeS001G038082F01AtanP4 q11EdgeS001G038082F01AtanP5 q11EdgeS001G038082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c85ee4814c69c3b7 : q11EdgeS001G038082F01AtanP6 = N3.frac (695122556606307336421363908073174864860186677921661060175124848893277648317477098976824158447190381165397599046098260561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanP6_exact : (q11EdgeS001G038082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G038082F01AtanP6 = N3.frac (695122556606307336421363908073174864860186677921661060175124848893277648317477098976824158447190381165397599046098260561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c85ee4814c69c3b7
  have hBridge2 : q11EdgeS001G038082F01AtanP5 = N3.frac (7385577922802073335854129800346514415767667463660695894220691940765852531635826248739838655917399801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5f2c8f97ab52415c
  have hBridge3 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9701490181 : Int) * (9701490181 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (94118911732039412761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F01AtanDown ^ 2) = (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanDown) := pow_two q11EdgeS001G038082F01AtanDown
  have hBridge10 : (q11EdgeS001G038082F01AtanDown ^ 2) = N3.frac (94118911732039412761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7385577922802073335854129800346514415767667463660695894220691940765852531635826248739838655917399801 : Int) * (94118911732039412761 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (695122556606307336421363908073174864860186677921661060175124848893277648317477098976824158447190381165397599046098260561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F01AtanP5 * (q11EdgeS001G038082F01AtanDown ^ 2)) = N3.frac (695122556606307336421363908073174864860186677921661060175124848893277648317477098976824158447190381165397599046098260561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (695122556606307336421363908073174864860186677921661060175124848893277648317477098976824158447190381165397599046098260561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (695122556606307336421363908073174864860186677921661060175124848893277648317477098976824158447190381165397599046098260561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F01AtanP5 * (q11EdgeS001G038082F01AtanDown ^ 2)) = q11EdgeS001G038082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F01AtanDown ^ 2) 5 q11EdgeS001G038082F01AtanP5 q11EdgeS001G038082F01AtanP6 q11EdgeS001G038082F01AtanP5_exact hBridge19
def q11EdgeS001G038082F01AtanSeries : QI := ⟨((81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259 : Rat) / (45045 * 2 ^ 494)), ((81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G038082F01AtanShifted : QI := ⟨((81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259 : Rat) / (45045 * 2 ^ 494)), ((81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G038082F01AtanPositive : QI := ⟨((67475980552809012140236638654040616616443521839531213364994695326740588466138899730060314001179728723716799786460649066330178716693765563403582062607839889953985571063 : Rat) / (859165191650390625 * 2 ^ 494)), ((67475980552848978511386671707226957041783120043099418873981617077022260406078586317711888551435105373190719729896827474927679414451205738304247511819534272874976728841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G038082F01AtanValue : QI := ⟨((1688318966347 : Rat) / 1099511627776), ((1688318966349 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_523c69c9085ef83e : q11EdgeS001G038082F01AtanSeries.lo = N3.frac (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6158422357193172 : q11EdgeS001G038082F01AtanSeries.hi = N3.frac (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanSeries_exact : atser q11EdgeS001G038082F01AtanRatio = q11EdgeS001G038082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082F01AtanRatio q11EdgeS001G038082F01AtanDown q11EdgeS001G038082F01AtanUp q11EdgeS001G038082F01AtanH0 q11EdgeS001G038082F01AtanP6 q11EdgeS001G038082F01AtanSeries
    q11EdgeS001G038082F01AtanDown_exact q11EdgeS001G038082F01AtanUp_exact q11EdgeS001G038082F01AtanH0_exact q11EdgeS001G038082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F01AtanDown = N3.frac (9701490181) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G038082F01AtanUp = N3.frac (38805960725) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082F01AtanH0 = N3.frac (8529456560303020335231164830547901581713870732736233568910971189522626956118893374161373443464955885706884230351741853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c73b4f2ea9e8448d
  have hBridge7 : q11EdgeS001G038082F01AtanP6 = N3.frac (695122556606307336421363908073174864860186677921661060175124848893277648317477098976824158447190381165397599046098260561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c85ee4814c69c3b7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9701490181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9701490181 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9701490181 : Int) * (8529456560303020335231164830547901581713870732736233568910971189522626956118893374161373443464955885706884230351741853 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (82748439069045786166888473968752996045151486065143845231712373858327655492113361938012523571249428142783495604861165763126245393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanH0) = N3.frac (82748439069045786166888473968752996045151486065143845231712373858327655492113361938012523571249428142783495604861165763126245393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9701490181 : Int) * (695122556606307336421363908073174864860186677921661060175124848893277648317477098976824158447190381165397599046098260561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6743724657507707306960125632799692580937102993684004262499023861987241822058775246416024719739005689913752144106697241193721051541 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanP6) = N3.frac (6743724657507707306960125632799692580937102993684004262499023861987241822058775246416024719739005689913752144106697241193721051541) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6743724657507707306960125632799692580937102993684004262499023861987241822058775246416024719739005689913752144106697241193721051541 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (6743724657507707306960125632799692580937102993684004262499023861987241822058775246416024719739005689913752144106697241193721051541 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanP6) / (13 : Rat)) = N3.frac (6743724657507707306960125632799692580937102993684004262499023861987241822058775246416024719739005689913752144106697241193721051541) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((82748439069045786166888473968752996045151486065143845231712373858327655492113361938012523571249428142783495604861165763126245393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (6743724657507707306960125632799692580937102993684004262499023861987241822058775246416024719739005689913752144106697241193721051541 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanH0) - ((q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanP6) / (13 : Rat))) = N3.frac (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((82748439069045786166888473968752996045151486065143845231712373858327655492113361938012523571249428142783495604861165763126245393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (6743724657507707306960125632799692580937102993684004262499023861987241822058775246416024719739005689913752144106697241193721051541 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (81279838675244120788740348246376993815745588844452019793433850706355163302442605661792136017857027703508206709892657174498368374748015704443140508115389 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanH0) + ((q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanP6) / (13 : Rat))) = N3.frac (81279838675244120788740348246376993815745588844452019793433850706355163302442605661792136017857027703508206709892657174498368374748015704443140508115389) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38805960725 : Int) * 274877906944 - (9701490181 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G038082F01AtanUp - q11EdgeS001G038082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((81279838675244120788740348246376993815745588844452019793433850706355163302442605661792136017857027703508206709892657174498368374748015704443140508115389 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanH0) + ((q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G038082F01AtanUp - q11EdgeS001G038082F01AtanDown)) = N3.frac (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082F01AtanSeries.lo = N3.frac (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_523c69c9085ef83e
  have hBridge52 : q11EdgeS001G038082F01AtanSeries.hi = N3.frac (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6158422357193172
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanH0) - ((q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanP6) / (13 : Rat))) = q11EdgeS001G038082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanH0) + ((q11EdgeS001G038082F01AtanDown * q11EdgeS001G038082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G038082F01AtanUp - q11EdgeS001G038082F01AtanDown)) = q11EdgeS001G038082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aceaab641c14300a : q11EdgeS001G038082F01AtanShifted.lo = N3.frac (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9163fe9f0ce34c69 : q11EdgeS001G038082F01AtanShifted.hi = N3.frac (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanShifted_exact : atanS q11EdgeS001G038082F01AtanReduced = q11EdgeS001G038082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082F01AtanReduced q11EdgeS001G038082F01AtanRatio q11EdgeS001G038082F01AtanIndex q11EdgeS001G038082F01AtanSeries q11EdgeS001G038082F01AtanShifted
    q11EdgeS001G038082F01AtanIndex_exact q11EdgeS001G038082F01AtanRatio_exact q11EdgeS001G038082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F01AtanSeries.lo = N3.frac (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_523c69c9085ef83e
  have hBridge5 : q11EdgeS001G038082F01AtanSeries.hi = N3.frac (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6158422357193172
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082F01AtanSeries.lo) = N3.frac (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082F01AtanSeries.hi) = N3.frac (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082F01AtanShifted.lo = N3.frac (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aceaab641c14300a
  have hBridge17 : q11EdgeS001G038082F01AtanShifted.hi = N3.frac (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9163fe9f0ce34c69
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082F01AtanSeries.lo) = q11EdgeS001G038082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082F01AtanSeries.hi) = q11EdgeS001G038082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_75a56a70ad0b6c01 : q11EdgeS001G038082F01AtanPositive.lo = N3.frac (67475980552809012140236638654040616616443521839531213364994695326740588466138899730060314001179728723716799786460649066330178716693765563403582062607839889953985571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cfbdc0f9b547974 : q11EdgeS001G038082F01AtanPositive.hi = N3.frac (67475980552848978511386671707226957041783120043099418873981617077022260406078586317711888551435105373190719729896827474927679414451205738304247511819534272874976728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G038082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F01AtanPositive_exact : atanP q11EdgeS001G038082F01AtanMagnitude = q11EdgeS001G038082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082F01AtanMagnitude q11EdgeS001G038082F01AtanReduced q11EdgeS001G038082F01AtanShifted q11EdgeS001G038082F01AtanPositive
    q11EdgeS001G038082F01AtanReduced_exact q11EdgeS001G038082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F01AtanMagnitude = N3.frac (4889131250569016975941) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (1 : Int) * 172556097175000000000 < (4889131250569016975941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4716575153394016975940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082F01AtanShifted.lo = N3.frac (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aceaab641c14300a
  have hBridge24 : q11EdgeS001G038082F01AtanShifted.hi = N3.frac (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9163fe9f0ce34c69
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (81279838677339509610237667439003828435029759356449445399332106195979465767856487052708488623055637359789901417776468232786641013789043936786241127604669 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67475980552809012140236638654040616616443521839531213364994695326740588466138899730060314001179728723716799786460649066330178716693765563403582062607839889953985571063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082F01AtanShifted.hi) = N3.frac (67475980552809012140236638654040616616443521839531213364994695326740588466138899730060314001179728723716799786460649066330178716693765563403582062607839889953985571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (81279838675244120742006336369848582178511918209150150207539726960125013763324370298220550190989715245845155402101347743396066016088603822970653620936259 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67475980552848978511386671707226957041783120043099418873981617077022260406078586317711888551435105373190719729896827474927679414451205738304247511819534272874976728841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082F01AtanShifted.lo) = N3.frac (67475980552848978511386671707226957041783120043099418873981617077022260406078586317711888551435105373190719729896827474927679414451205738304247511819534272874976728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082F01AtanPositive.lo = N3.frac (67475980552809012140236638654040616616443521839531213364994695326740588466138899730060314001179728723716799786460649066330178716693765563403582062607839889953985571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75a56a70ad0b6c01
  have hBridge46 : q11EdgeS001G038082F01AtanPositive.hi = N3.frac (67475980552848978511386671707226957041783120043099418873981617077022260406078586317711888551435105373190719729896827474927679414451205738304247511819534272874976728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1cfbdc0f9b547974
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67475980552809012140236638654040616616443521839531213364994695326740588466138899730060314001179728723716799786460649066330178716693765563403582062607839889953985571063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67475980552809012140236638654040616616443521839531213364994695326740588466138899730060314001179728723716799786460649066330178716693765563403582062607839889953985571063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082F01AtanShifted.hi) = q11EdgeS001G038082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67475980552848978511386671707226957041783120043099418873981617077022260406078586317711888551435105373190719729896827474927679414451205738304247511819534272874976728841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67475980552848978511386671707226957041783120043099418873981617077022260406078586317711888551435105373190719729896827474927679414451205738304247511819534272874976728841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082F01AtanShifted.lo) = q11EdgeS001G038082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082F01AtanValue_exact : atanI q11EdgeS001G038082F01AtanArgument = q11EdgeS001G038082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082F01AtanArgument q11EdgeS001G038082F01AtanMagnitude q11EdgeS001G038082F01AtanPositive q11EdgeS001G038082F01AtanValue
    q11EdgeS001G038082F01AtanMagnitude_exact q11EdgeS001G038082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F01AtanArgument = N3.frac (4889131250569016975941) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (0 : Int) * 172556097175000000000 ≤ (4889131250569016975941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4889131250569016975941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082F01AtanPositive.lo = N3.frac (67475980552809012140236638654040616616443521839531213364994695326740588466138899730060314001179728723716799786460649066330178716693765563403582062607839889953985571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75a56a70ad0b6c01
  have hBridge10 : q11EdgeS001G038082F01AtanPositive.hi = N3.frac (67475980552848978511386671707226957041783120043099418873981617077022260406078586317711888551435105373190719729896827474927679414451205738304247511819534272874976728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1cfbdc0f9b547974
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1688318966347 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67475980552809012140236638654040616616443521839531213364994695326740588466138899730060314001179728723716799786460649066330178716693765563403582062607839889953985571063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35666338948614403718615370781745616943656407193105949118567905835836099664836447069966101657678877873058845471613677170765945213648122083672190299291384978296052645888 rfl
  have hInt13 : (67475980552809012140236638654040616616443521839531213364994695326740588466138899730060314001179728723716799786460649066330178716693765563403582062607839889953985571063 : Int) * 1099511627776 < ((1688318966347 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8277149629193055675942143973264750632107843849501433847197945803640422202393659917008644721225808327220655813499998244335759181499859419959635006308615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G038082F01AtanPositive.lo) = N3.frac (1688318966347) 1099511627776 := root129_rdn_cert (1688318966347 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1688318966349 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67475980552848978511386671707226957041783120043099418873981617077022260406078586317711888551435105373190719729896827474927679414451205738304247511819534272874976728841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35666340170279551749174200540349067762975206775999496500542155378268085049663974963695651637824882739801712992283227152243080338468947748392711974186226466087675887615 rfl
  have hInt17 : (67475980552848978511386671707226957041783120043099418873981617077022260406078586317711888551435105373190719729896827474927679414451205738304247511819534272874976728841 : Int) * 1099511627776 ≤ (1688318966349 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8277148407527907645383314214661299812789044266607886465223696261208436817566132023279094741079803460477788292830448262858624056679033755239113331413773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G038082F01AtanPositive.hi) = N3.frac (1688318966349) 1099511627776 := root129_rup_cert (1688318966349 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082F01AtanValue.lo = N3.frac (1688318966347) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G038082F01AtanValue.hi = N3.frac (1688318966349) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688318966347 : Int) * 1099511627776 = (1688318966347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082F01AtanPositive.lo) = q11EdgeS001G038082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688318966349 : Int) * 1099511627776 = (1688318966349 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082F01AtanPositive.hi) = q11EdgeS001G038082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082F01 : EV := ⟨⟨((222314407217 : Rat) / 137438953472), ((1778515257741 : Rat) / 1099511627776)⟩, ⟨((1496288245579 : Rat) / 1099511627776), ((374072061395 : Rat) / 274877906944)⟩, ⟨((1688318966347 : Rat) / 1099511627776), ((1688318966349 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G038082F01AtU_exact : edge q11EdgeS001G038082F01U q11EdgeS001G038082Y = q11EdgeS001G038082F01 := by
  refine q11Edge082_exact q11EdgeS001G038082F01U q11EdgeS001G038082Y q11EdgeS001G038082F01LogArgument q11EdgeS001G038082F01AtanArgument q11EdgeS001G038082F01LogValue q11EdgeS001G038082F01AtanValue q11EdgeS001G038082F01
    q11EdgeS001G038082F01LogArgument_exact q11EdgeS001G038082F01AtanArgument_exact q11EdgeS001G038082F01LogValue_exact q11EdgeS001G038082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F01U = N3.frac (4889131250569016975941) (1254542340027424045000) := rfl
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
  have hInt18 : (0 : Int) * 1254542340027424045000 ≤ (4889131250569016975941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4889131250569016975941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082F01LogValue.lo = N3.frac (1496288245579) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G038082F01LogValue.hi = N3.frac (374072061395) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1496288245579 : Int) * (1099511627776 : Int) = (1496288245579 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.lo) = N3.frac (1496288245579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (374072061395 : Int) * (274877906944 : Int) = (374072061395 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.hi) = N3.frac (374072061395) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082F01AtanValue.lo = N3.frac (1688318966347) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G038082F01AtanValue.hi = N3.frac (1688318966349) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1496288245579 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (396776617803 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.lo) - (1 : Rat)) = N3.frac (396776617803) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4889131250569016975941 : Int) * (396776617803 : Int) * (1379383890397465092198152273920000 : Int) = (1939892961595726274936361003277623 : Int) * 1254542340027424045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.lo) - (1 : Rat))) = N3.frac (1939892961595726274936361003277623) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (331582665960929108701478912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (1688318966347 : Int) * (331582665960929108701478912 : Int) = (70031185485425117011953125 : Int) * 250908468005484809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082F01AtanValue.lo) = N3.frac (70031185485425117011953125) (331582665960929108701478912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (331582665960929108701478912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1939892961595726274936361003277623 : Int) * 331582665960929108701478912 + (70031185485425117011953125 : Int) * 1379383890397465092198152273920000) * (1379383890397465092198152273920000 : Int) = (2231222693215094761706086003277623 : Int) * 1379383890397465092198152273920000 * 331582665960929108701478912 := rfl
  have hBridge57 : ((q11EdgeS001G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F01AtanValue.lo)) = N3.frac (2231222693215094761706086003277623) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((374072061395 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (99194154451 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.hi) - (1 : Rat)) = N3.frac (99194154451) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4889131250569016975941 : Int) * (99194154451 : Int) * (344845972599366273049538068480000 : Int) = (484973240400153851546732505063391 : Int) * 1254542340027424045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.hi) - (1 : Rat))) = N3.frac (484973240400153851546732505063391) (344845972599366273049538068480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4310574657492078413119225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (1688318966349 : Int) * (4310574657492078413119225856 : Int) = (910405411311604996762734375 : Int) * 250908468005484809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082F01AtanValue.hi) = N3.frac (910405411311604996762734375) (4310574657492078413119225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4310574657492078413119225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((484973240400153851546732505063391 : Int) * 4310574657492078413119225856 + (910405411311604996762734375 : Int) * 344845972599366273049538068480000) * (344845972599366273049538068480000 : Int) = (557805673305082251287751255063391 : Int) * 344845972599366273049538068480000 * 4310574657492078413119225856 := rfl
  have hBridge77 : ((q11EdgeS001G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F01AtanValue.hi)) = N3.frac (557805673305082251287751255063391) (344845972599366273049538068480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1379383890397465092198152273920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1778515257736 : Int) * 1379383890397465092198152273920000 ≤ (2231222693215094761706086003277623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545508405689658115826064920936448 rfl
  have hInt80 : (2231222693215094761706086003277623 : Int) * 1099511627776 < ((1778515257736 : Int)+1) * 1379383890397465092198152273920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 833875484707806976372087352983551 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F01AtanValue.lo))) = N3.frac (1778515257736) 1099511627776 := root129_rdn_cert (1778515257736 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344845972599366273049538068480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1778515257741 : Int)-1) * 344845972599366273049538068480000 < (557805673305082251287751255063391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195771093599640974687030441148415 rfl
  have hInt84 : (557805673305082251287751255063391 : Int) * 1099511627776 ≤ (1778515257741 : Int) * 344845972599366273049538068480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149074878999725298362507627331584 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F01AtanValue.hi))) = N3.frac (1778515257741) 1099511627776 := root129_rup_cert (1778515257741 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082F01.g.lo = N3.frac (222314407217) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1778515257736 : Int) * 137438953472 = (222314407217 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F01AtanValue.lo))) = q11EdgeS001G038082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082F01.g.hi = N3.frac (1778515257741) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1778515257741 : Int) * 1099511627776 = (1778515257741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F01AtanValue.hi))) = q11EdgeS001G038082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082F01.l.lo = N3.frac (1496288245579) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1496288245579 : Int) * 1099511627776 = (1496288245579 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.lo) = q11EdgeS001G038082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082F01.l.hi = N3.frac (374072061395) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (374072061395 : Int) * 274877906944 = (374072061395 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F01LogValue.hi) = q11EdgeS001G038082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082F01.a.lo = N3.frac (1688318966347) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1688318966347 : Int) * 1099511627776 = (1688318966347 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G038082F01AtanValue.lo = q11EdgeS001G038082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082F01.a.hi = N3.frac (1688318966349) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1688318966349 : Int) * 1099511627776 = (1688318966349 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G038082F01AtanValue.hi = q11EdgeS001G038082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082F01_exact : edge (q11EdgeS001G038082X + frequencyEdge 1) q11EdgeS001G038082Y = q11EdgeS001G038082F01 := by
  rw [q11EdgeS001G038082F01U_exact]
  exact q11EdgeS001G038082F01AtU_exact

end Li2Lean.P0.Q11Data
end
