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
def q11EdgeS001G038082F02U : Rat := ((6143673590596441020941 : Rat) / 1254542340027424045000)
def q11EdgeS001G038082F02LogArgument : Rat := ((37774500794464434040032084187841142400525481 : Rat) / 1573876482921484851173882678244162025000000)
def q11EdgeS001G038082F02AtanArgument : Rat := ((6143673590596441020941 : Rat) / 172556097175000000000)
theorem q11EdgeS001G038082F02U_exact : q11EdgeS001G038082X + frequencyEdge 2 = q11EdgeS001G038082F02U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 2 + (5 : Int) * 1254542340027424045000) * (1254542340027424045000 : Int) = (6143673590596441020941 : Int) * 1254542340027424045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G038082X + frequencyEdge 2) = N3.frac (6143673590596441020941) (1254542340027424045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082F02U = N3.frac (6143673590596441020941) (1254542340027424045000) := rfl
  have hInt9 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6143673590596441020941 : Int) * 1254542340027424045000 = (6143673590596441020941 : Int) * 1254542340027424045000 := rfl
  have hBridge12 : (q11EdgeS001G038082X + frequencyEdge 2) = q11EdgeS001G038082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082F02LogArgument_exact : q11EdgeS001G038082F02U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082F02LogArgument := by
  have hBridge1 : q11EdgeS001G038082F02U = N3.frac (6143673590596441020941) (1254542340027424045000) := rfl
  have hInt2 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6143673590596441020941 : Int) * (6143673590596441020941 : Int) * (1573876482921484851173882678244162025000000 : Int) = (37744725187792165997051459187841142400525481 : Int) * 1254542340027424045000 * 1254542340027424045000 := rfl
  have hBridge6 : (q11EdgeS001G038082F02U * q11EdgeS001G038082F02U) = N3.frac (37744725187792165997051459187841142400525481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02U ^ 2) = (q11EdgeS001G038082F02U * q11EdgeS001G038082F02U) := pow_two q11EdgeS001G038082F02U
  have hBridge8 : (q11EdgeS001G038082F02U ^ 2) = N3.frac (37744725187792165997051459187841142400525481) (1573876482921484851173882678244162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37744725187792165997051459187841142400525481 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 1573876482921484851173882678244162025000000) * (1573876482921484851173882678244162025000000 : Int) = (37774500794464434040032084187841142400525481 : Int) * 1573876482921484851173882678244162025000000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082F02U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (37774500794464434040032084187841142400525481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082F02LogArgument = N3.frac (37774500794464434040032084187841142400525481) (1573876482921484851173882678244162025000000) := rfl
  have hInt23 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37774500794464434040032084187841142400525481 : Int) * 1573876482921484851173882678244162025000000 = (37774500794464434040032084187841142400525481 : Int) * 1573876482921484851173882678244162025000000 := rfl
  have hBridge26 : ((q11EdgeS001G038082F02U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082F02AtanArgument_exact : q11EdgeS001G038082F02U / q11EdgeS001G038082Y = q11EdgeS001G038082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G038082F02U = N3.frac (6143673590596441020941) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6143673590596441020941 : Int) * 250908468005484809 * (172556097175000000000 : Int) = (6143673590596441020941 : Int) * 1254542340027424045000 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082F02U / q11EdgeS001G038082Y) = N3.frac (6143673590596441020941) (172556097175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082F02AtanArgument = N3.frac (6143673590596441020941) (172556097175000000000) := rfl
  have hInt10 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6143673590596441020941 : Int) * 172556097175000000000 = (6143673590596441020941 : Int) * 172556097175000000000 := rfl
  have hBridge13 : (q11EdgeS001G038082F02U / q11EdgeS001G038082Y) = q11EdgeS001G038082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082F02LogK : Int := 5
def q11EdgeS001G038082F02LogDown : Rat := ((412332854059 : Rat) / 549755813888)
def q11EdgeS001G038082F02LogUp : Rat := ((824665708119 : Rat) / 1099511627776)
def q11EdgeS001G038082F02LogY : Rat := ((-137422959829 : Rat) / 962088667947)
theorem q11EdgeS001G038082F02LogK_exact : logRed q11EdgeS001G038082F02LogArgument = q11EdgeS001G038082F02LogK := by
  have hBridge1 : q11EdgeS001G038082F02LogArgument = N3.frac (37774500794464434040032084187841142400525481) (1573876482921484851173882678244162025000000) := rfl
  have hInt2 : (1573876482921484851173882678244162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (466495624510530349040364879702904944472921 : Int) * 37774500794464434040032084187841142400525481 + (-11196329273550936231858127235848456730044759 : Int) * 1573876482921484851173882678244162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082F02LogArgument.num = (37774500794464434040032084187841142400525481 : Int) ∧ q11EdgeS001G038082F02LogArgument.den = (1573876482921484851173882678244162025000000 : Nat) := N3.canonical hInt2 (466495624510530349040364879702904944472921) (-11196329273550936231858127235848456730044759) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37774500794464434040032084187841142400525481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37774500794464434040032084187841142400525481 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37774500794464434040032084187841142400525481 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (37774500794464434040032084187841142400525481 : Int) * 1 * (25182023726743757618782122851906592400000000 : Int) = (37774500794464434040032084187841142400525481 : Int) * 1573876482921484851173882678244162025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082F02LogArgument / pow2z (4 : Int)) = N3.frac (37774500794464434040032084187841142400525481) (25182023726743757618782122851906592400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25182023726743757618782122851906592400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25182023726743757618782122851906592399999999 rfl
  have hInt41 : (4 : Int) * 25182023726743757618782122851906592400000000 < (37774500794464434040032084187841142400525481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12595407476418271644967761155897057601576442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G038082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G038082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37774500794464434040032084187841142400525481 : Int) - (Nat.log2 1573876482921484851173882678244162025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G038082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G038082F02LogDown_exact : rdn (q11EdgeS001G038082F02LogArgument / pow2z q11EdgeS001G038082F02LogK) = q11EdgeS001G038082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G038082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G038082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F02LogArgument = N3.frac (37774500794464434040032084187841142400525481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50364047453487515237564245703813184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37774500794464434040032084187841142400525481 : Int) * 1 * (50364047453487515237564245703813184800000000 : Int) = (37774500794464434040032084187841142400525481 : Int) * 1573876482921484851173882678244162025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F02LogArgument / pow2z q11EdgeS001G038082F02LogK) = N3.frac (37774500794464434040032084187841142400525481) (50364047453487515237564245703813184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50364047453487515237564245703813184800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824665708118 : Int) * 50364047453487515237564245703813184800000000 ≤ (37774500794464434040032084187841142400525481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28558659436027155785446092228389565675360256 rfl
  have hInt18 : (37774500794464434040032084187841142400525481 : Int) * 1099511627776 < ((824665708118 : Int)+1) * 50364047453487515237564245703813184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21805388017460359452118153475423619124639743 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082F02LogArgument / pow2z q11EdgeS001G038082F02LogK)) = N3.frac (824665708118) 1099511627776 := root129_rdn_cert (824665708118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082F02LogDown = N3.frac (412332854059) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824665708118 : Int) * 549755813888 = (412332854059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082F02LogArgument / pow2z q11EdgeS001G038082F02LogK)) = q11EdgeS001G038082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082F02LogUp_exact : rup (q11EdgeS001G038082F02LogArgument / pow2z q11EdgeS001G038082F02LogK) = q11EdgeS001G038082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G038082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G038082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F02LogArgument = N3.frac (37774500794464434040032084187841142400525481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50364047453487515237564245703813184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37774500794464434040032084187841142400525481 : Int) * 1 * (50364047453487515237564245703813184800000000 : Int) = (37774500794464434040032084187841142400525481 : Int) * 1573876482921484851173882678244162025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F02LogArgument / pow2z q11EdgeS001G038082F02LogK) = N3.frac (37774500794464434040032084187841142400525481) (50364047453487515237564245703813184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50364047453487515237564245703813184800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824665708119 : Int)-1) * 50364047453487515237564245703813184800000000 < (37774500794464434040032084187841142400525481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28558659436027155785446092228389565675360255 rfl
  have hInt18 : (37774500794464434040032084187841142400525481 : Int) * 1099511627776 ≤ (824665708119 : Int) * 50364047453487515237564245703813184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21805388017460359452118153475423619124639744 rfl
  have hBridge19 : (rup (q11EdgeS001G038082F02LogArgument / pow2z q11EdgeS001G038082F02LogK)) = N3.frac (824665708119) 1099511627776 := root129_rup_cert (824665708119 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082F02LogUp = N3.frac (824665708119) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824665708119 : Int) * 1099511627776 = (824665708119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082F02LogArgument / pow2z q11EdgeS001G038082F02LogK)) = q11EdgeS001G038082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082F02LogY_exact : logCoordinate q11EdgeS001G038082F02LogDown = q11EdgeS001G038082F02LogY := by
  have hBridge1 : q11EdgeS001G038082F02LogDown = N3.frac (412332854059) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((412332854059 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-137422959829 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082F02LogDown - (1 : Rat)) = N3.frac (-137422959829) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((412332854059 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (962088667947 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082F02LogDown + (1 : Rat)) = N3.frac (962088667947) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-137422959829 : Int) * 549755813888 * (962088667947 : Int) = (-137422959829 : Int) * 549755813888 * (962088667947 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082F02LogDown - (1 : Rat)) / (q11EdgeS001G038082F02LogDown + (1 : Rat))) = N3.frac (-137422959829) (962088667947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082F02LogDown = ((q11EdgeS001G038082F02LogDown - (1 : Rat)) / (q11EdgeS001G038082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082F02LogDown = N3.frac (-137422959829) (962088667947) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt23 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-137422959829 : Int) * 962088667947 = (-137422959829 : Int) * 962088667947 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082F02LogDown = q11EdgeS001G038082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082F02LogH0 : Rat := ((263385441352808897012568728548074728081016272952979636758985951129168004217374696995673701357357863746292794301294841995308 : Rat) / 261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865)
def q11EdgeS001G038082F02LogH1 : Rat := ((95372296083835630066627864232495308046349498903321417100695662052298807409377002163277211568362923 : Rat) / 282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985)
def q11EdgeS001G038082F02LogH2 : Rat := ((61967706015143909188283959010477116461684186926487204120907628174303751008 : Rat) / 305317238244338226908804357279819147877362477007932086575808697426500594665)
def q11EdgeS001G038082F02LogH3 : Rat := ((9576436535647111443109211545611204334156567895815 : Rat) / 65970704567040885787522873452485518209157642079037)
def q11EdgeS001G038082F02LogH4 : Rat := ((1150191809322869734058452 : Rat) / 10181760654912361077142899)
def q11EdgeS001G038082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082F02LogP1 : Rat := ((18885069888162947709241 : Rat) / 925614604992032825194809)
def q11EdgeS001G038082F02LogP2 : Rat := ((356645864680798890298238128825962889476796081 : Rat) / 856762396974556958279517837045266470248800546481)
def q11EdgeS001G038082F02LogP3 : Rat := ((6735282079821192481615084074996569319054226645615830114423036284521 : Rat) / 793031787647631758204686642285244539941201238981641783313788824484417129)
def q11EdgeS001G038082F02LogP4 : Rat := ((127196272793914713344799839297070154908507950679720509994576000063210794280610520856958561 : Rat) / 734041804869588326177824744514305993050929564974943125113710144118359708202433296069244241483361)
def q11EdgeS001G038082F02LogP5 : Rat := ((2402110501226918723903792939920598975879281407815389318059066128098968672210697239819073664521476417749413762201 : Rat) / 679439815262002835673984498245059079982469008971005712093021690262984466198521122337337376128743153071718204763957073049)
def q11EdgeS001G038082F02LogP6 : Rat := ((45364024694760488251337582584666510838732705981360796192630843544766889933327043242463259160432267889073968486914367428809332464199441 : Rat) / 628899416219598510473456013648288186489644126206501295437482227823592644483488449430387750509952748188688820449589402825914352703392546868602641)
theorem q11EdgeS001G038082F02LogH6_exact : hsum (q11EdgeS001G038082F02LogY ^ 2) 6 0 = q11EdgeS001G038082F02LogH6 := by
  have hBridge1 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt2 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge6 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge8 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082F02LogH5_exact : hsum (q11EdgeS001G038082F02LogY ^ 2) 5 1 = q11EdgeS001G038082F02LogH5 := by
  have hBridge1 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt2 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge6 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge8 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18885069888162947709241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 925614604992032825194809 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH6)) = q11EdgeS001G038082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F02LogY ^ 2) 5 0 q11EdgeS001G038082F02LogH6 q11EdgeS001G038082F02LogH5 q11EdgeS001G038082F02LogH6_exact hBridge32
theorem q11EdgeS001G038082F02LogH4_exact : hsum (q11EdgeS001G038082F02LogY ^ 2) 4 2 = q11EdgeS001G038082F02LogH4 := by
  have hBridge1 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt2 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge6 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge8 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F02LogH4 = N3.frac (1150191809322869734058452) (10181760654912361077142899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10181760654912361077142899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18885069888162947709241 : Int) * (1 : Int) * (10181760654912361077142899 : Int) = (18885069888162947709241 : Int) * 925614604992032825194809 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH5) = N3.frac (18885069888162947709241) (10181760654912361077142899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10181760654912361077142899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10181760654912361077142899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10181760654912361077142899 + (18885069888162947709241 : Int) * 9) * (10181760654912361077142899 : Int) = (1150191809322869734058452 : Int) * 9 * 10181760654912361077142899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH5)) = N3.frac (1150191809322869734058452) (10181760654912361077142899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10181760654912361077142899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10181760654912361077142899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1150191809322869734058452 : Int) * 10181760654912361077142899 = (1150191809322869734058452 : Int) * 10181760654912361077142899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH5)) = q11EdgeS001G038082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F02LogY ^ 2) 4 1 q11EdgeS001G038082F02LogH5 q11EdgeS001G038082F02LogH4 q11EdgeS001G038082F02LogH5_exact hBridge32
theorem q11EdgeS001G038082F02LogH3_exact : hsum (q11EdgeS001G038082F02LogY ^ 2) 3 3 = q11EdgeS001G038082F02LogH3 := by
  have hBridge1 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt2 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge6 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge8 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F02LogH3 = N3.frac (9576436535647111443109211545611204334156567895815) (65970704567040885787522873452485518209157642079037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F02LogH4 = N3.frac (1150191809322869734058452) (10181760654912361077142899) := rfl
  have hInt19 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10181760654912361077142899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9424386366720126541074696207497931172736806011291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18885069888162947709241 : Int) * (1150191809322869734058452 : Int) * (9424386366720126541074696207497931172736806011291 : Int) = (21721452703854986004930762587610451631394554932 : Int) * 925614604992032825194809 * 10181760654912361077142899 := rfl
  have hBridge23 : ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH4) = N3.frac (21721452703854986004930762587610451631394554932) (9424386366720126541074696207497931172736806011291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9424386366720126541074696207497931172736806011291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65970704567040885787522873452485518209157642079037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9424386366720126541074696207497931172736806011291 + (21721452703854986004930762587610451631394554932 : Int) * 7) * (65970704567040885787522873452485518209157642079037 : Int) = (9576436535647111443109211545611204334156567895815 : Int) * 7 * 9424386366720126541074696207497931172736806011291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH4)) = N3.frac (9576436535647111443109211545611204334156567895815) (65970704567040885787522873452485518209157642079037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65970704567040885787522873452485518209157642079037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65970704567040885787522873452485518209157642079037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9576436535647111443109211545611204334156567895815 : Int) * 65970704567040885787522873452485518209157642079037 = (9576436535647111443109211545611204334156567895815 : Int) * 65970704567040885787522873452485518209157642079037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH4)) = q11EdgeS001G038082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F02LogY ^ 2) 3 2 q11EdgeS001G038082F02LogH4 q11EdgeS001G038082F02LogH3 q11EdgeS001G038082F02LogH4_exact hBridge32
theorem q11EdgeS001G038082F02LogH2_exact : hsum (q11EdgeS001G038082F02LogY ^ 2) 2 4 = q11EdgeS001G038082F02LogH2 := by
  have hBridge1 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt2 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge6 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge8 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F02LogH2 = N3.frac (61967706015143909188283959010477116461684186926487204120907628174303751008) (305317238244338226908804357279819147877362477007932086575808697426500594665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F02LogH3 = N3.frac (9576436535647111443109211545611204334156567895815) (65970704567040885787522873452485518209157642079037) := rfl
  have hInt19 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65970704567040885787522873452485518209157642079037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61063447648867645381760871455963829575472495401586417315161739485300118933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18885069888162947709241 : Int) * (9576436535647111443109211545611204334156567895815 : Int) * (61063447648867645381760871455963829575472495401586417315161739485300118933 : Int) = (180851673255252761304617510902657377242338304980157361149177737800726415 : Int) * 925614604992032825194809 * 65970704567040885787522873452485518209157642079037 := rfl
  have hBridge23 : ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH3) = N3.frac (180851673255252761304617510902657377242338304980157361149177737800726415) (61063447648867645381760871455963829575472495401586417315161739485300118933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61063447648867645381760871455963829575472495401586417315161739485300118933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (305317238244338226908804357279819147877362477007932086575808697426500594665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61063447648867645381760871455963829575472495401586417315161739485300118933 + (180851673255252761304617510902657377242338304980157361149177737800726415 : Int) * 5) * (305317238244338226908804357279819147877362477007932086575808697426500594665 : Int) = (61967706015143909188283959010477116461684186926487204120907628174303751008 : Int) * 5 * 61063447648867645381760871455963829575472495401586417315161739485300118933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH3)) = N3.frac (61967706015143909188283959010477116461684186926487204120907628174303751008) (305317238244338226908804357279819147877362477007932086575808697426500594665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (305317238244338226908804357279819147877362477007932086575808697426500594665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305317238244338226908804357279819147877362477007932086575808697426500594665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61967706015143909188283959010477116461684186926487204120907628174303751008 : Int) * 305317238244338226908804357279819147877362477007932086575808697426500594665 = (61967706015143909188283959010477116461684186926487204120907628174303751008 : Int) * 305317238244338226908804357279819147877362477007932086575808697426500594665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH3)) = q11EdgeS001G038082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F02LogY ^ 2) 2 3 q11EdgeS001G038082F02LogH3 q11EdgeS001G038082F02LogH2 q11EdgeS001G038082F02LogH3_exact hBridge32
theorem q11EdgeS001G038082F02LogH1_exact : hsum (q11EdgeS001G038082F02LogY ^ 2) 1 5 = q11EdgeS001G038082F02LogH1 := by
  have hBridge1 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt2 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge6 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge8 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F02LogH1 = N3.frac (95372296083835630066627864232495308046349498903321417100695662052298807409377002163277211568362923) (282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F02LogH2 = N3.frac (61967706015143909188283959010477116461684186926487204120907628174303751008) (305317238244338226908804357279819147877362477007932086575808697426500594665) := rfl
  have hInt19 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (305317238244338226908804357279819147877362477007932086575808697426500594665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18885069888162947709241 : Int) * (61967706015143909188283959010477116461684186926487204120907628174303751008 : Int) * (282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 : Int) = (1170264458905128207140355353159372271480204731537049377769526890442644856731395834390867244664928 : Int) * 925614604992032825194809 * 305317238244338226908804357279819147877362477007932086575808697426500594665 := rfl
  have hBridge23 : ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH2) = N3.frac (1170264458905128207140355353159372271480204731537049377769526890442644856731395834390867244664928) (282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 + (1170264458905128207140355353159372271480204731537049377769526890442644856731395834390867244664928 : Int) * 3) * (282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 : Int) = (95372296083835630066627864232495308046349498903321417100695662052298807409377002163277211568362923 : Int) * 3 * 282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH2)) = N3.frac (95372296083835630066627864232495308046349498903321417100695662052298807409377002163277211568362923) (282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95372296083835630066627864232495308046349498903321417100695662052298807409377002163277211568362923 : Int) * 282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 = (95372296083835630066627864232495308046349498903321417100695662052298807409377002163277211568362923 : Int) * 282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH2)) = q11EdgeS001G038082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F02LogY ^ 2) 1 4 q11EdgeS001G038082F02LogH2 q11EdgeS001G038082F02LogH1 q11EdgeS001G038082F02LogH2_exact hBridge32
theorem q11EdgeS001G038082F02LogH0_exact : hsum (q11EdgeS001G038082F02LogY ^ 2) 0 6 = q11EdgeS001G038082F02LogH0 := by
  have hBridge1 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt2 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge6 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge8 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F02LogH0 = N3.frac (263385441352808897012568728548074728081016272952979636758985951129168004217374696995673701357357863746292794301294841995308) (261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F02LogH1 = N3.frac (95372296083835630066627864232495308046349498903321417100695662052298807409377002163277211568362923) (282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985) := rfl
  have hInt19 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18885069888162947709241 : Int) * (95372296083835630066627864232495308046349498903321417100695662052298807409377002163277211568362923 : Int) * (261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 : Int) = (1801112476937805278084696723726982287765704499142437603172600377918984730944064895798811547791749813681285467171368871443 : Int) * 925614604992032825194809 * 282606094874791505578462526638007807324607882515353103168778405485568487657936818986659032971093985 := rfl
  have hBridge23 : ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH1) = N3.frac (1801112476937805278084696723726982287765704499142437603172600377918984730944064895798811547791749813681285467171368871443) (261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 + (1801112476937805278084696723726982287765704499142437603172600377918984730944064895798811547791749813681285467171368871443 : Int) * 1) * (261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 : Int) = (263385441352808897012568728548074728081016272952979636758985951129168004217374696995673701357357863746292794301294841995308 : Int) * 1 * 261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH1)) = N3.frac (263385441352808897012568728548074728081016272952979636758985951129168004217374696995673701357357863746292794301294841995308) (261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263385441352808897012568728548074728081016272952979636758985951129168004217374696995673701357357863746292794301294841995308 : Int) * 261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 = (263385441352808897012568728548074728081016272952979636758985951129168004217374696995673701357357863746292794301294841995308 : Int) * 261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082F02LogY ^ 2) * q11EdgeS001G038082F02LogH1)) = q11EdgeS001G038082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F02LogY ^ 2) 0 5 q11EdgeS001G038082F02LogH1 q11EdgeS001G038082F02LogH0 q11EdgeS001G038082F02LogH1_exact hBridge32
theorem q11EdgeS001G038082F02LogP0_exact : (q11EdgeS001G038082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082F02LogP0 := by
  have hBridge1 : q11EdgeS001G038082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082F02LogP1_exact : (q11EdgeS001G038082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082F02LogP1 := by
  have hBridge1 : q11EdgeS001G038082F02LogP1 = N3.frac (18885069888162947709241) (925614604992032825194809) := rfl
  have hBridge2 : q11EdgeS001G038082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt4 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge8 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge10 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18885069888162947709241 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 1 * 925614604992032825194809 := rfl
  have hBridge15 : (q11EdgeS001G038082F02LogP0 * (q11EdgeS001G038082F02LogY ^ 2)) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18885069888162947709241 : Int) * 925614604992032825194809 = (18885069888162947709241 : Int) * 925614604992032825194809 := rfl
  have hBridge19 : (q11EdgeS001G038082F02LogP0 * (q11EdgeS001G038082F02LogY ^ 2)) = q11EdgeS001G038082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F02LogY ^ 2) 0 q11EdgeS001G038082F02LogP0 q11EdgeS001G038082F02LogP1 q11EdgeS001G038082F02LogP0_exact hBridge19
theorem q11EdgeS001G038082F02LogP2_exact : (q11EdgeS001G038082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082F02LogP2 := by
  have hBridge1 : q11EdgeS001G038082F02LogP2 = N3.frac (356645864680798890298238128825962889476796081) (856762396974556958279517837045266470248800546481) := rfl
  have hBridge2 : q11EdgeS001G038082F02LogP1 = N3.frac (18885069888162947709241) (925614604992032825194809) := rfl
  have hBridge3 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt4 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge8 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge10 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge9.trans hBridge8
  have hInt11 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (856762396974556958279517837045266470248800546481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18885069888162947709241 : Int) * (18885069888162947709241 : Int) * (856762396974556958279517837045266470248800546481 : Int) = (356645864680798890298238128825962889476796081 : Int) * 925614604992032825194809 * 925614604992032825194809 := rfl
  have hBridge15 : (q11EdgeS001G038082F02LogP1 * (q11EdgeS001G038082F02LogY ^ 2)) = N3.frac (356645864680798890298238128825962889476796081) (856762396974556958279517837045266470248800546481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856762396974556958279517837045266470248800546481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (856762396974556958279517837045266470248800546481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (356645864680798890298238128825962889476796081 : Int) * 856762396974556958279517837045266470248800546481 = (356645864680798890298238128825962889476796081 : Int) * 856762396974556958279517837045266470248800546481 := rfl
  have hBridge19 : (q11EdgeS001G038082F02LogP1 * (q11EdgeS001G038082F02LogY ^ 2)) = q11EdgeS001G038082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F02LogY ^ 2) 1 q11EdgeS001G038082F02LogP1 q11EdgeS001G038082F02LogP2 q11EdgeS001G038082F02LogP1_exact hBridge19
theorem q11EdgeS001G038082F02LogP3_exact : (q11EdgeS001G038082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082F02LogP3 := by
  have hBridge1 : q11EdgeS001G038082F02LogP3 = N3.frac (6735282079821192481615084074996569319054226645615830114423036284521) (793031787647631758204686642285244539941201238981641783313788824484417129) := rfl
  have hBridge2 : q11EdgeS001G038082F02LogP2 = N3.frac (356645864680798890298238128825962889476796081) (856762396974556958279517837045266470248800546481) := rfl
  have hBridge3 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt4 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge8 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge10 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge9.trans hBridge8
  have hInt11 : (856762396974556958279517837045266470248800546481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (793031787647631758204686642285244539941201238981641783313788824484417129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356645864680798890298238128825962889476796081 : Int) * (18885069888162947709241 : Int) * (793031787647631758204686642285244539941201238981641783313788824484417129 : Int) = (6735282079821192481615084074996569319054226645615830114423036284521 : Int) * 856762396974556958279517837045266470248800546481 * 925614604992032825194809 := rfl
  have hBridge15 : (q11EdgeS001G038082F02LogP2 * (q11EdgeS001G038082F02LogY ^ 2)) = N3.frac (6735282079821192481615084074996569319054226645615830114423036284521) (793031787647631758204686642285244539941201238981641783313788824484417129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (793031787647631758204686642285244539941201238981641783313788824484417129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (793031787647631758204686642285244539941201238981641783313788824484417129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6735282079821192481615084074996569319054226645615830114423036284521 : Int) * 793031787647631758204686642285244539941201238981641783313788824484417129 = (6735282079821192481615084074996569319054226645615830114423036284521 : Int) * 793031787647631758204686642285244539941201238981641783313788824484417129 := rfl
  have hBridge19 : (q11EdgeS001G038082F02LogP2 * (q11EdgeS001G038082F02LogY ^ 2)) = q11EdgeS001G038082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F02LogY ^ 2) 2 q11EdgeS001G038082F02LogP2 q11EdgeS001G038082F02LogP3 q11EdgeS001G038082F02LogP2_exact hBridge19
theorem q11EdgeS001G038082F02LogP4_exact : (q11EdgeS001G038082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082F02LogP4 := by
  have hBridge1 : q11EdgeS001G038082F02LogP4 = N3.frac (127196272793914713344799839297070154908507950679720509994576000063210794280610520856958561) (734041804869588326177824744514305993050929564974943125113710144118359708202433296069244241483361) := rfl
  have hBridge2 : q11EdgeS001G038082F02LogP3 = N3.frac (6735282079821192481615084074996569319054226645615830114423036284521) (793031787647631758204686642285244539941201238981641783313788824484417129) := rfl
  have hBridge3 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt4 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge8 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge10 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge9.trans hBridge8
  have hInt11 : (793031787647631758204686642285244539941201238981641783313788824484417129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (734041804869588326177824744514305993050929564974943125113710144118359708202433296069244241483361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6735282079821192481615084074996569319054226645615830114423036284521 : Int) * (18885069888162947709241 : Int) * (734041804869588326177824744514305993050929564974943125113710144118359708202433296069244241483361 : Int) = (127196272793914713344799839297070154908507950679720509994576000063210794280610520856958561 : Int) * 793031787647631758204686642285244539941201238981641783313788824484417129 * 925614604992032825194809 := rfl
  have hBridge15 : (q11EdgeS001G038082F02LogP3 * (q11EdgeS001G038082F02LogY ^ 2)) = N3.frac (127196272793914713344799839297070154908507950679720509994576000063210794280610520856958561) (734041804869588326177824744514305993050929564974943125113710144118359708202433296069244241483361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (734041804869588326177824744514305993050929564974943125113710144118359708202433296069244241483361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (734041804869588326177824744514305993050929564974943125113710144118359708202433296069244241483361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127196272793914713344799839297070154908507950679720509994576000063210794280610520856958561 : Int) * 734041804869588326177824744514305993050929564974943125113710144118359708202433296069244241483361 = (127196272793914713344799839297070154908507950679720509994576000063210794280610520856958561 : Int) * 734041804869588326177824744514305993050929564974943125113710144118359708202433296069244241483361 := rfl
  have hBridge19 : (q11EdgeS001G038082F02LogP3 * (q11EdgeS001G038082F02LogY ^ 2)) = q11EdgeS001G038082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F02LogY ^ 2) 3 q11EdgeS001G038082F02LogP3 q11EdgeS001G038082F02LogP4 q11EdgeS001G038082F02LogP3_exact hBridge19
theorem q11EdgeS001G038082F02LogP5_exact : (q11EdgeS001G038082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082F02LogP5 := by
  have hBridge1 : q11EdgeS001G038082F02LogP5 = N3.frac (2402110501226918723903792939920598975879281407815389318059066128098968672210697239819073664521476417749413762201) (679439815262002835673984498245059079982469008971005712093021690262984466198521122337337376128743153071718204763957073049) := rfl
  have hBridge2 : q11EdgeS001G038082F02LogP4 = N3.frac (127196272793914713344799839297070154908507950679720509994576000063210794280610520856958561) (734041804869588326177824744514305993050929564974943125113710144118359708202433296069244241483361) := rfl
  have hBridge3 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt4 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge8 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge10 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge9.trans hBridge8
  have hInt11 : (734041804869588326177824744514305993050929564974943125113710144118359708202433296069244241483361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (679439815262002835673984498245059079982469008971005712093021690262984466198521122337337376128743153071718204763957073049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127196272793914713344799839297070154908507950679720509994576000063210794280610520856958561 : Int) * (18885069888162947709241 : Int) * (679439815262002835673984498245059079982469008971005712093021690262984466198521122337337376128743153071718204763957073049 : Int) = (2402110501226918723903792939920598975879281407815389318059066128098968672210697239819073664521476417749413762201 : Int) * 734041804869588326177824744514305993050929564974943125113710144118359708202433296069244241483361 * 925614604992032825194809 := rfl
  have hBridge15 : (q11EdgeS001G038082F02LogP4 * (q11EdgeS001G038082F02LogY ^ 2)) = N3.frac (2402110501226918723903792939920598975879281407815389318059066128098968672210697239819073664521476417749413762201) (679439815262002835673984498245059079982469008971005712093021690262984466198521122337337376128743153071718204763957073049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (679439815262002835673984498245059079982469008971005712093021690262984466198521122337337376128743153071718204763957073049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (679439815262002835673984498245059079982469008971005712093021690262984466198521122337337376128743153071718204763957073049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2402110501226918723903792939920598975879281407815389318059066128098968672210697239819073664521476417749413762201 : Int) * 679439815262002835673984498245059079982469008971005712093021690262984466198521122337337376128743153071718204763957073049 = (2402110501226918723903792939920598975879281407815389318059066128098968672210697239819073664521476417749413762201 : Int) * 679439815262002835673984498245059079982469008971005712093021690262984466198521122337337376128743153071718204763957073049 := rfl
  have hBridge19 : (q11EdgeS001G038082F02LogP4 * (q11EdgeS001G038082F02LogY ^ 2)) = q11EdgeS001G038082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F02LogY ^ 2) 4 q11EdgeS001G038082F02LogP4 q11EdgeS001G038082F02LogP5 q11EdgeS001G038082F02LogP4_exact hBridge19
theorem q11EdgeS001G038082F02LogP6_exact : (q11EdgeS001G038082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082F02LogP6 := by
  have hBridge1 : q11EdgeS001G038082F02LogP6 = N3.frac (45364024694760488251337582584666510838732705981360796192630843544766889933327043242463259160432267889073968486914367428809332464199441) (628899416219598510473456013648288186489644126206501295437482227823592644483488449430387750509952748188688820449589402825914352703392546868602641) := rfl
  have hBridge2 : q11EdgeS001G038082F02LogP5 = N3.frac (2402110501226918723903792939920598975879281407815389318059066128098968672210697239819073664521476417749413762201) (679439815262002835673984498245059079982469008971005712093021690262984466198521122337337376128743153071718204763957073049) := rfl
  have hBridge3 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hInt4 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge8 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge10 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge9.trans hBridge8
  have hInt11 : (679439815262002835673984498245059079982469008971005712093021690262984466198521122337337376128743153071718204763957073049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (628899416219598510473456013648288186489644126206501295437482227823592644483488449430387750509952748188688820449589402825914352703392546868602641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2402110501226918723903792939920598975879281407815389318059066128098968672210697239819073664521476417749413762201 : Int) * (18885069888162947709241 : Int) * (628899416219598510473456013648288186489644126206501295437482227823592644483488449430387750509952748188688820449589402825914352703392546868602641 : Int) = (45364024694760488251337582584666510838732705981360796192630843544766889933327043242463259160432267889073968486914367428809332464199441 : Int) * 679439815262002835673984498245059079982469008971005712093021690262984466198521122337337376128743153071718204763957073049 * 925614604992032825194809 := rfl
  have hBridge15 : (q11EdgeS001G038082F02LogP5 * (q11EdgeS001G038082F02LogY ^ 2)) = N3.frac (45364024694760488251337582584666510838732705981360796192630843544766889933327043242463259160432267889073968486914367428809332464199441) (628899416219598510473456013648288186489644126206501295437482227823592644483488449430387750509952748188688820449589402825914352703392546868602641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (628899416219598510473456013648288186489644126206501295437482227823592644483488449430387750509952748188688820449589402825914352703392546868602641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (628899416219598510473456013648288186489644126206501295437482227823592644483488449430387750509952748188688820449589402825914352703392546868602641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45364024694760488251337582584666510838732705981360796192630843544766889933327043242463259160432267889073968486914367428809332464199441 : Int) * 628899416219598510473456013648288186489644126206501295437482227823592644483488449430387750509952748188688820449589402825914352703392546868602641 = (45364024694760488251337582584666510838732705981360796192630843544766889933327043242463259160432267889073968486914367428809332464199441 : Int) * 628899416219598510473456013648288186489644126206501295437482227823592644483488449430387750509952748188688820449589402825914352703392546868602641 := rfl
  have hBridge19 : (q11EdgeS001G038082F02LogP5 * (q11EdgeS001G038082F02LogY ^ 2)) = q11EdgeS001G038082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F02LogY ^ 2) 5 q11EdgeS001G038082F02LogP5 q11EdgeS001G038082F02LogP6 q11EdgeS001G038082F02LogP5_exact hBridge19
def q11EdgeS001G038082F02LogPositive : QI := ⟨((3494349789031 : Rat) / 1099511627776), ((436793723635 : Rat) / 137438953472)⟩
theorem q11EdgeS001G038082F02LogPositive_exact : logPos q11EdgeS001G038082F02LogArgument q11EdgeS001G038082F02LogK = q11EdgeS001G038082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082F02LogArgument q11EdgeS001G038082F02LogK q11EdgeS001G038082F02LogDown q11EdgeS001G038082F02LogUp q11EdgeS001G038082F02LogY q11EdgeS001G038082F02LogH0 q11EdgeS001G038082F02LogP6 q11EdgeS001G038082F02LogPositive
    q11EdgeS001G038082F02LogDown_exact q11EdgeS001G038082F02LogUp_exact q11EdgeS001G038082F02LogY_exact q11EdgeS001G038082F02LogH0_exact q11EdgeS001G038082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F02LogDown = N3.frac (412332854059) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G038082F02LogUp = N3.frac (824665708119) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082F02LogY = N3.frac (-137422959829) (962088667947) := rfl
  have hBridge7 : q11EdgeS001G038082F02LogH0 = N3.frac (263385441352808897012568728548074728081016272952979636758985951129168004217374696995673701357357863746292794301294841995308) (261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865) := rfl
  have hBridge8 : q11EdgeS001G038082F02LogP6 = N3.frac (45364024694760488251337582584666510838732705981360796192630843544766889933327043242463259160432267889073968486914367428809332464199441) (628899416219598510473456013648288186489644126206501295437482227823592644483488449430387750509952748188688820449589402825914352703392546868602641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (412332854059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412332854058 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (962088667947 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962088667946 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-137422959829 : Int) * 1 < (0 : Int) * 962088667947 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137422959828 rfl
  have hBridge16 : q11EdgeS001G038082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G038082F02LogY) = N3.frac (137422959829) (962088667947) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-137422959829) (962088667947))
  have hInt18 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-137422959829 : Int) * (263385441352808897012568728548074728081016272952979636758985951129168004217374696995673701357357863746292794301294841995308 : Int) * (251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155 : Int) = (-36195206926570492470472030491363678852367597535512619828185138116799011833756385569077514048423932483184050118939001194206113490482332 : Int) * 962088667947 * 261584328875871091734484031824347745793250568453837199155813350751249019486430632099874889809566113932611508834123473123865 := rfl
  have hBridge22 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogH0) = N3.frac (-36195206926570492470472030491363678852367597535512619828185138116799011833756385569077514048423932483184050118939001194206113490482332) (251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36195206926570492470472030491363678852367597535512619828185138116799011833756385569077514048423932483184050118939001194206113490482332 : Int) * (251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155 : Int) = (-72390413853140984940944060982727357704735195071025239656370276233598023667512771138155028096847864966368100237878002388412226980964664 : Int) * 1 * 251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogH0)) = N3.frac (-72390413853140984940944060982727357704735195071025239656370276233598023667512771138155028096847864966368100237878002388412226980964664) (251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (628899416219598510473456013648288186489644126206501295437482227823592644483488449430387750509952748188688820449589402825914352703392546868602641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (605057001623359457376552624472378233096598039292085585578777185182286228231066540148242221791826209470767544278836122227871137124715673804661680916936248027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137422959829 : Int) * (45364024694760488251337582584666510838732705981360796192630843544766889933327043242463259160432267889073968486914367428809332464199441 : Int) * (605057001623359457376552624472378233096598039292085585578777185182286228231066540148242221791826209470767544278836122227871137124715673804661680916936248027 : Int) = (6234058543309834563739991067050595910352757751345012717935364558278884278476866751828374370612499816395578599386845027332210912527985361187255589 : Int) * 962088667947 * 628899416219598510473456013648288186489644126206501295437482227823592644483488449430387750509952748188688820449589402825914352703392546868602641 := rfl
  have hBridge32 : ((-q11EdgeS001G038082F02LogY) * q11EdgeS001G038082F02LogP6) = N3.frac (6234058543309834563739991067050595910352757751345012717935364558278884278476866751828374370612499816395578599386845027332210912527985361187255589) (605057001623359457376552624472378233096598039292085585578777185182286228231066540148242221791826209470767544278836122227871137124715673804661680916936248027) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (962088667947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-137422959829 : Int) * (-137422959829 : Int) * (925614604992032825194809 : Int) = (18885069888162947709241 : Int) * 962088667947 * 962088667947 := rfl
  have hBridge37 : (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) = N3.frac (18885069888162947709241) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G038082F02LogY ^ 2) = (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogY) := pow_two q11EdgeS001G038082F02LogY
  have hBridge39 : (q11EdgeS001G038082F02LogY ^ 2) = N3.frac (18885069888162947709241) (925614604992032825194809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 925614604992032825194809 - (18885069888162947709241 : Int) * 1) * (925614604992032825194809 : Int) = (906729535103869877485568 : Int) * 1 * 925614604992032825194809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G038082F02LogY ^ 2)) = N3.frac (906729535103869877485568) (925614604992032825194809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (605057001623359457376552624472378233096598039292085585578777185182286228231066540148242221791826209470767544278836122227871137124715673804661680916936248027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (925614604992032825194809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (592712183704158821188906002818086530530926066177557046536776889573518765243413310391717774925668416072594600966228219435111662438509709619700431938759163904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (906729535103869877485568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6234058543309834563739991067050595910352757751345012717935364558278884278476866751828374370612499816395578599386845027332210912527985361187255589 : Int) * 925614604992032825194809 * (592712183704158821188906002818086530530926066177557046536776889573518765243413310391717774925668416072594600966228219435111662438509709619700431938759163904 : Int) = (6234058543309834563739991067050595910352757751345012717935364558278884278476866751828374370612499816395578599386845027332210912527985361187255589 : Int) * 605057001623359457376552624472378233096598039292085585578777185182286228231066540148242221791826209470767544278836122227871137124715673804661680916936248027 * (906729535103869877485568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G038082F02LogY) * q11EdgeS001G038082F02LogP6) / ((1 : Rat) - (q11EdgeS001G038082F02LogY ^ 2))) = N3.frac (6234058543309834563739991067050595910352757751345012717935364558278884278476866751828374370612499816395578599386845027332210912527985361187255589) (592712183704158821188906002818086530530926066177557046536776889573518765243413310391717774925668416072594600966228219435111662438509709619700431938759163904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (592712183704158821188906002818086530530926066177557046536776889573518765243413310391717774925668416072594600966228219435111662438509709619700431938759163904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (296356091852079410594453001409043265265463033088778523268388444786759382621706655195858887462834208036297300483114109717555831219254854809850215969379581952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6234058543309834563739991067050595910352757751345012717935364558278884278476866751828374370612499816395578599386845027332210912527985361187255589 : Int) * (296356091852079410594453001409043265265463033088778523268388444786759382621706655195858887462834208036297300483114109717555831219254854809850215969379581952 : Int) = (6234058543309834563739991067050595910352757751345012717935364558278884278476866751828374370612499816395578599386845027332210912527985361187255589 : Int) * 1 * 592712183704158821188906002818086530530926066177557046536776889573518765243413310391717774925668416072594600966228219435111662438509709619700431938759163904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G038082F02LogY) * q11EdgeS001G038082F02LogP6) / ((1 : Rat) - (q11EdgeS001G038082F02LogY ^ 2)))) = N3.frac (6234058543309834563739991067050595910352757751345012717935364558278884278476866751828374370612499816395578599386845027332210912527985361187255589) (296356091852079410594453001409043265265463033088778523268388444786759382621706655195858887462834208036297300483114109717555831219254854809850215969379581952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G038082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G038082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G038082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G038082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((824665708119 : Int) * 549755813888 - (412332854059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G038082F02LogUp - q11EdgeS001G038082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824665708118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (412332854059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (824665708118 : Int) = (1 : Int) * 1099511627776 * (412332854059 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G038082F02LogUp - q11EdgeS001G038082F02LogDown) / q11EdgeS001G038082F02LogDown) = N3.frac (1) (824665708118) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (296356091852079410594453001409043265265463033088778523268388444786759382621706655195858887462834208036297300483114109717555831219254854809850215969379581952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16299585051864367582694915077497379589600466819882818779761364463271766044193866035772238810455881441996351526571276034465570717059017014541761878315877007360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72390413853140984940944060982727357704735195071025239656370276233598023667512771138155028096847864966368100237878002388412226980964664 : Int) * 296356091852079410594453001409043265265463033088778523268388444786759382621706655195858887462834208036297300483114109717555831219254854809850215969379581952 - (6234058543309834563739991067050595910352757751345012717935364558278884278476866751828374370612499816395578599386845027332210912527985361187255589 : Int) * 251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155) * (16299585051864367582694915077497379589600466819882818779761364463271766044193866035772238810455881441996351526571276034465570717059017014541761878315877007360 : Int) = (-4688466164559678004382007295234034775641634653460245403642221232655171751081560196505091598093628704530868252203470987023090226800455439167372710702397483763 : Int) * 251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155 * 296356091852079410594453001409043265265463033088778523268388444786759382621706655195858887462834208036297300483114109717555831219254854809850215969379581952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082F02LogY) * q11EdgeS001G038082F02LogP6) / ((1 : Rat) - (q11EdgeS001G038082F02LogY ^ 2))))) = N3.frac (-4688466164559678004382007295234034775641634653460245403642221232655171751081560196505091598093628704530868252203470987023090226800455439167372710702397483763) (16299585051864367582694915077497379589600466819882818779761364463271766044193866035772238810455881441996351526571276034465570717059017014541761878315877007360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G038082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16299585051864367582694915077497379589600466819882818779761364463271766044193866035772238810455881441996351526571276034465570717059017014541761878315877007360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (310889912640845634130380918073604194442757927320152640910365380540309258350255318370289589127652767982413321048188706101714529362850513735614049497907200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4688466164559678004382007295234034775641634653460245403642221232655171751081560196505091598093628704530868252203470987023090226800455439167372710702397483763 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 16299585051864367582694915077497379589600466819882818779761364463271766044193866035772238810455881441996351526571276034465570717059017014541761878315877007360) * (310889912640845634130380918073604194442757927320152640910365380540309258350255318370289589127652767982413321048188706101714529362850513735614049497907200000000000000000000 : Int) = (988036936768043587378205969435607120759449264573939185693847043366777368425868868491025595461774487141367485938739399778159004257515449596907857752144646029257020812026137 : Int) * 16299585051864367582694915077497379589600466819882818779761364463271766044193866035772238810455881441996351526571276034465570717059017014541761878315877007360 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082F02LogY) * q11EdgeS001G038082F02LogP6) / ((1 : Rat) - (q11EdgeS001G038082F02LogY ^ 2))))) + ((q11EdgeS001G038082F02LogK : Rat) * L2.lo)) = N3.frac (988036936768043587378205969435607120759449264573939185693847043366777368425868868491025595461774487141367485938739399778159004257515449596907857752144646029257020812026137) (310889912640845634130380918073604194442757927320152640910365380540309258350255318370289589127652767982413321048188706101714529362850513735614049497907200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (296356091852079410594453001409043265265463033088778523268388444786759382621706655195858887462834208036297300483114109717555831219254854809850215969379581952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (776170716755446075366424527499875218552403181899181846655303069679607906866374573132011371926470544856969120312917906403122415098048429263893422776946524160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72390413853140984940944060982727357704735195071025239656370276233598023667512771138155028096847864966368100237878002388412226980964664 : Int) * 296356091852079410594453001409043265265463033088778523268388444786759382621706655195858887462834208036297300483114109717555831219254854809850215969379581952 + (6234058543309834563739991067050595910352757751345012717935364558278884278476866751828374370612499816395578599386845027332210912527985361187255589 : Int) * 251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155) * (776170716755446075366424527499875218552403181899181846655303069679607906866374573132011371926470544856969120312917906403122415098048429263893422776946524160 : Int) = (-223260293517806264981805975867744559917431862062925811952108087318203888079565853612982678828214643988737774876188444813835108275900582799490205760561874713 : Int) * 251667318523996786556114383983228679032340612266952770296613819525627860904189892878585852202238867051455444257263675237064532786255155 * 296356091852079410594453001409043265265463033088778523268388444786759382621706655195858887462834208036297300483114109717555831219254854809850215969379581952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F02LogY) * q11EdgeS001G038082F02LogP6) / ((1 : Rat) - (q11EdgeS001G038082F02LogY ^ 2))))) = N3.frac (-223260293517806264981805975867744559917431862062925811952108087318203888079565853612982678828214643988737774876188444813835108275900582799490205760561874713) (776170716755446075366424527499875218552403181899181846655303069679607906866374573132011371926470544856969120312917906403122415098048429263893422776946524160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (776170716755446075366424527499875218552403181899181846655303069679607906866374573132011371926470544856969120312917906403122415098048429263893422776946524160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824665708118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5433195017288122527564971692499126529866822273294272926587121487757255348064622011924079603485293813998783842190425344821856905686339004847253959438625669120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-223260293517806264981805975867744559917431862062925811952108087318203888079565853612982678828214643988737774876188444813835108275900582799490205760561874713 : Int) * 824665708118 + (1 : Int) * 776170716755446075366424527499875218552403181899181846655303069679607906866374573132011371926470544856969120312917906403122415098048429263893422776946524160) * (5433195017288122527564971692499126529866822273294272926587121487757255348064622011924079603485293813998783842190425344821856905686339004847253959438625669120 : Int) = (-1562822054618055494323871812395552239433950480450792705875687332324566681246306694779183924647561055523834714346097213004816205196267387998055908748854047151 : Int) * 776170716755446075366424527499875218552403181899181846655303069679607906866374573132011371926470544856969120312917906403122415098048429263893422776946524160 * 824665708118 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F02LogY) * q11EdgeS001G038082F02LogP6) / ((1 : Rat) - (q11EdgeS001G038082F02LogY ^ 2))))) + ((q11EdgeS001G038082F02LogUp - q11EdgeS001G038082F02LogDown) / q11EdgeS001G038082F02LogDown)) = N3.frac (-1562822054618055494323871812395552239433950480450792705875687332324566681246306694779183924647561055523834714346097213004816205196267387998055908748854047151) (5433195017288122527564971692499126529866822273294272926587121487757255348064622011924079603485293813998783842190425344821856905686339004847253959438625669120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G038082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5433195017288122527564971692499126529866822273294272926587121487757255348064622011924079603485293813998783842190425344821856905686339004847253959438625669120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (103629970880281878043460306024534731480919309106717546970121793513436419450085106123429863042550922660804440349396235367238176454283504578538016499302400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1562822054618055494323871812395552239433950480450792705875687332324566681246306694779183924647561055523834714346097213004816205196267387998055908748854047151 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5433195017288122527564971692499126529866822273294272926587121487757255348064622011924079603485293813998783842190425344821856905686339004847253959438625669120) * (103629970880281878043460306024534731480919309106717546970121793513436419450085106123429863042550922660804440349396235367238176454283504578538016499302400000000000000000000 : Int) = (329345645593833383912572065440192276688424882189366003436207640565547835635933180915998976349628430045926112810786177306542499359518277862370144720438459047453685138328141 : Int) * 5433195017288122527564971692499126529866822273294272926587121487757255348064622011924079603485293813998783842190425344821856905686339004847253959438625669120 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F02LogY) * q11EdgeS001G038082F02LogP6) / ((1 : Rat) - (q11EdgeS001G038082F02LogY ^ 2))))) + ((q11EdgeS001G038082F02LogUp - q11EdgeS001G038082F02LogDown) / q11EdgeS001G038082F02LogDown)) + ((q11EdgeS001G038082F02LogK : Rat) * L2.hi)) = N3.frac (329345645593833383912572065440192276688424882189366003436207640565547835635933180915998976349628430045926112810786177306542499359518277862370144720438459047453685138328141) (103629970880281878043460306024534731480919309106717546970121793513436419450085106123429863042550922660804440349396235367238176454283504578538016499302400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (310889912640845634130380918073604194442757927320152640910365380540309258350255318370289589127652767982413321048188706101714529362850513735614049497907200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494349789031 : Int) * 310889912640845634130380918073604194442757927320152640910365380540309258350255318370289589127652767982413321048188706101714529362850513735614049497907200000000000000000000 ≤ (988036936768043587378205969435607120759449264573939185693847043366777368425868868491025595461774487141367485938739399778159004257515449596907857752144646029257020812026137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239427600195759382577577580190796287999753210820927367614558049613999529483664807266223614663365568121871916345791957267978746931720159094004314615798672907167209527181312 rfl
  have hInt115 : (988036936768043587378205969435607120759449264573939185693847043366777368425868868491025595461774487141367485938739399778159004257515449596907857752144646029257020812026137 : Int) * 1099511627776 < ((3494349789031 : Int)+1) * 310889912640845634130380918073604194442757927320152640910365380540309258350255318370289589127652767982413321048188706101714529362850513735614049497907200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71462312445086251552803337882807906443004716499225273295807330926309728866590511104065974464287199860541404702396748833735782431130354641609734882108527092832790472818687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082F02LogY) * q11EdgeS001G038082F02LogP6) / ((1 : Rat) - (q11EdgeS001G038082F02LogY ^ 2))))) + ((q11EdgeS001G038082F02LogK : Rat) * L2.lo))) = N3.frac (3494349789031) 1099511627776 := root129_rdn_cert (3494349789031 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (103629970880281878043460306024534731480919309106717546970121793513436419450085106123429863042550922660804440349396235367238176454283504578538016499302400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494349789080 : Int)-1) * 103629970880281878043460306024534731480919309106717546970121793513436419450085106123429863042550922660804440349396235367238176454283504578538016499302400000000000000000000 < (329345645593833383912572065440192276688424882189366003436207640565547835635933180915998976349628430045926112810786177306542499359518277862370144720438459047453685138328141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37453592210921790910472166653131903453980958506907575936087327376728114713059944542007810664729138632344380091732805525230821595614774473619173060426174412954038138044415 rfl
  have hInt119 : (329345645593833383912572065440192276688424882189366003436207640565547835635933180915998976349628430045926112810786177306542499359518277862370144720438459047453685138328141 : Int) * 1099511627776 ≤ (3494349789080 : Int) * 103629970880281878043460306024534731480919309106717546970121793513436419450085106123429863042550922660804440349396235367238176454283504578538016499302400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66176378669360087132988139371402828026938350599809971034034466136708304737025161581422052377821784028460060257663429842007354858668730104918843438876225587045961861955584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F02LogY) * q11EdgeS001G038082F02LogP6) / ((1 : Rat) - (q11EdgeS001G038082F02LogY ^ 2))))) + ((q11EdgeS001G038082F02LogUp - q11EdgeS001G038082F02LogDown) / q11EdgeS001G038082F02LogDown)) + ((q11EdgeS001G038082F02LogK : Rat) * L2.hi))) = N3.frac (3494349789080) 1099511627776 := root129_rup_cert (3494349789080 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G038082F02LogPositive.lo = N3.frac (3494349789031) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G038082F02LogPositive.hi = N3.frac (436793723635) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494349789031 : Int) * 1099511627776 = (3494349789031 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082F02LogY) * q11EdgeS001G038082F02LogP6) / ((1 : Rat) - (q11EdgeS001G038082F02LogY ^ 2))))) + ((q11EdgeS001G038082F02LogK : Rat) * L2.lo))) = q11EdgeS001G038082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494349789080 : Int) * 137438953472 = (436793723635 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G038082F02LogY * q11EdgeS001G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F02LogY) * q11EdgeS001G038082F02LogP6) / ((1 : Rat) - (q11EdgeS001G038082F02LogY ^ 2))))) + ((q11EdgeS001G038082F02LogUp - q11EdgeS001G038082F02LogDown) / q11EdgeS001G038082F02LogDown)) + ((q11EdgeS001G038082F02LogK : Rat) * L2.hi))) = q11EdgeS001G038082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G038082F02LogValue : QI := ⟨((3494349789031 : Rat) / 1099511627776), ((436793723635 : Rat) / 137438953472)⟩
theorem q11EdgeS001G038082F02LogValue_exact : logI q11EdgeS001G038082F02LogArgument = q11EdgeS001G038082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082F02LogArgument q11EdgeS001G038082F02LogK q11EdgeS001G038082F02LogPositive q11EdgeS001G038082F02LogValue q11EdgeS001G038082F02LogK_exact q11EdgeS001G038082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F02LogArgument = N3.frac (37774500794464434040032084187841142400525481) (1573876482921484851173882678244162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt7 : (0 : Int) * 1573876482921484851173882678244162025000000 < (37774500794464434040032084187841142400525481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37774500794464434040032084187841142400525480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082F02LogPositive.lo = N3.frac (3494349789031) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G038082F02LogPositive.hi = N3.frac (436793723635) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G038082F02LogValue.lo = N3.frac (3494349789031) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G038082F02LogValue.hi = N3.frac (436793723635) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3494349789031 : Int) * 1099511627776 = (3494349789031 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G038082F02LogPositive.lo = q11EdgeS001G038082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (436793723635 : Int) * 137438953472 = (436793723635 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G038082F02LogPositive.hi = q11EdgeS001G038082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082F02AtanMagnitude : Rat := ((6143673590596441020941 : Rat) / 172556097175000000000)
def q11EdgeS001G038082F02AtanReduced : Rat := ((172556097175000000000 : Rat) / 6143673590596441020941)
def q11EdgeS001G038082F02AtanRatio : Rat := ((172556097175000000000 : Rat) / 6143673590596441020941)
def q11EdgeS001G038082F02AtanDown : Rat := ((30881757061 : Rat) / 1099511627776)
def q11EdgeS001G038082F02AtanUp : Rat := ((15440878531 : Rat) / 549755813888)
def q11EdgeS001G038082F02AtanIndex : Nat := 0
theorem q11EdgeS001G038082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082F02AtanArgument = q11EdgeS001G038082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082F02AtanArgument = N3.frac (6143673590596441020941) (172556097175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (0 : Int) * 172556097175000000000 ≤ (6143673590596441020941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6143673590596441020941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082F02AtanMagnitude = N3.frac (6143673590596441020941) (172556097175000000000) := rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6143673590596441020941 : Int) * 172556097175000000000 = (6143673590596441020941 : Int) * 172556097175000000000 := rfl
  have hBridge11 : q11EdgeS001G038082F02AtanArgument = q11EdgeS001G038082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082F02AtanMagnitude = q11EdgeS001G038082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G038082F02AtanMagnitude = N3.frac (6143673590596441020941) (172556097175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (1 : Int) * 172556097175000000000 < (6143673590596441020941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5971117493421441020940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6143673590596441020941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6143673590596441020941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 172556097175000000000 * (6143673590596441020941 : Int) = (172556097175000000000 : Int) * 1 * (6143673590596441020941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082F02AtanMagnitude) = N3.frac (172556097175000000000) (6143673590596441020941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082F02AtanReduced = N3.frac (172556097175000000000) (6143673590596441020941) := rfl
  have hInt14 : (6143673590596441020941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6143673590596441020941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (172556097175000000000 : Int) * 6143673590596441020941 = (172556097175000000000 : Int) * 6143673590596441020941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082F02AtanMagnitude) = q11EdgeS001G038082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082F02AtanIndex_exact : atIdx q11EdgeS001G038082F02AtanReduced = q11EdgeS001G038082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G038082F02AtanReduced = N3.frac (172556097175000000000) (6143673590596441020941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6143673590596441020941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6143673590596441020940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (172556097175000000000 : Int) * 8 < (1 : Int) * 6143673590596441020941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4763224813196441020940 rfl
  have hBridge13 : q11EdgeS001G038082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082F02AtanIndex]
theorem q11EdgeS001G038082F02AtanRatio_exact : (q11EdgeS001G038082F02AtanReduced - (q11EdgeS001G038082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082F02AtanReduced * ((q11EdgeS001G038082F02AtanIndex : Rat) / 4)) = q11EdgeS001G038082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G038082F02AtanReduced = N3.frac (172556097175000000000) (6143673590596441020941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6143673590596441020941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6143673590596441020941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((172556097175000000000 : Int) * 1 - (0 : Int) * 6143673590596441020941) * (6143673590596441020941 : Int) = (172556097175000000000 : Int) * 6143673590596441020941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082F02AtanReduced - ((q11EdgeS001G038082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (172556097175000000000) (6143673590596441020941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6143673590596441020941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172556097175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6143673590596441020941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082F02AtanReduced * ((q11EdgeS001G038082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082F02AtanReduced * ((q11EdgeS001G038082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6143673590596441020941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6143673590596441020941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (172556097175000000000 : Int) * 1 * (6143673590596441020941 : Int) = (172556097175000000000 : Int) * 6143673590596441020941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082F02AtanReduced - ((q11EdgeS001G038082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082F02AtanReduced * ((q11EdgeS001G038082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (172556097175000000000) (6143673590596441020941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082F02AtanRatio = N3.frac (172556097175000000000) (6143673590596441020941) := rfl
  have hInt35 : (6143673590596441020941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6143673590596441020941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (172556097175000000000 : Int) * 6143673590596441020941 = (172556097175000000000 : Int) * 6143673590596441020941 := rfl
  have hBridge38 : ((q11EdgeS001G038082F02AtanReduced - ((q11EdgeS001G038082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082F02AtanReduced * ((q11EdgeS001G038082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082F02AtanDown_exact : rdn q11EdgeS001G038082F02AtanRatio = q11EdgeS001G038082F02AtanDown := by
  have hBridge1 : q11EdgeS001G038082F02AtanRatio = N3.frac (172556097175000000000) (6143673590596441020941) := rfl
  have hInt2 : 0 < (6143673590596441020941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30881757061 : Int) * 6143673590596441020941 ≤ (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 677019432885224385599 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 < ((30881757061 : Int)+1) * 6143673590596441020941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5466654157711216635341 rfl
  have hBridge5 : (rdn q11EdgeS001G038082F02AtanRatio) = N3.frac (30881757061) 1099511627776 := root129_rdn_cert (30881757061 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30881757061 : Int) * 1099511627776 = (30881757061 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082F02AtanRatio) = q11EdgeS001G038082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082F02AtanUp_exact : rup q11EdgeS001G038082F02AtanRatio = q11EdgeS001G038082F02AtanUp := by
  have hBridge1 : q11EdgeS001G038082F02AtanRatio = N3.frac (172556097175000000000) (6143673590596441020941) := rfl
  have hInt2 : 0 < (6143673590596441020941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30881757062 : Int)-1) * 6143673590596441020941 < (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 677019432885224385598 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 ≤ (30881757062 : Int) * 6143673590596441020941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5466654157711216635342 rfl
  have hBridge5 : (rup q11EdgeS001G038082F02AtanRatio) = N3.frac (30881757062) 1099511627776 := root129_rup_cert (30881757062 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082F02AtanUp = N3.frac (15440878531) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30881757062 : Int) * 549755813888 = (15440878531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082F02AtanRatio) = q11EdgeS001G038082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082F02AtanH0 : Rat := ((8945144142795919397562279941140460673750651099203711025670145567069316081084169639741948434493924063361595419069259781679773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G038082F02AtanH1 : Rat := ((2465897970841461838129296758472454529171001944699936254095560366771236483622557215496911563293937627 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G038082F02AtanH2 : Rat := ((1223735503409613058599330200498410543839410030483001387112042422766611667693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G038082F02AtanH3 : Rat := ((144599943638296234070023080458905375095179000689615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G038082F02AtanH4 : Rat := ((13289600869488349311548447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G038082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082F02AtanP1 : Rat := ((953682919174623357721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G038082F02AtanP2 : Rat := ((909511110325431188064382252259756330313841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G038082F02AtanP3 : Rat := ((867385210716910139336459693343815410937671161262567093140516361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G038082F02AtanP4 : Rat := ((827210459805398662276015565599137306308697801282166278047411251837977272825556173281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G038082F02AtanP5 : Rat := ((788896486078995036231236730939660784312458329744198364898602677475562525031639313178778995316627925252601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G038082F02AtanP6 : Rat := ((752357103770418604032928851418543916994045681581701455903353865974182005281047891591795089737713723116990835873161993708682321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G038082F02AtanH6_exact : hsum (-q11EdgeS001G038082F02AtanDown ^ 2) 6 0 = q11EdgeS001G038082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge8 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (-953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082F02AtanH5_exact : hsum (-q11EdgeS001G038082F02AtanDown ^ 2) 5 1 = q11EdgeS001G038082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge8 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (-953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-953682919174623357721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH6)) = q11EdgeS001G038082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F02AtanDown ^ 2) 5 0 q11EdgeS001G038082F02AtanH6 q11EdgeS001G038082F02AtanH5 q11EdgeS001G038082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_daf2327b4b8ade9f : q11EdgeS001G038082F02AtanH4 = N3.frac (13289600869488349311548447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanH4_exact : hsum (-q11EdgeS001G038082F02AtanDown ^ 2) 4 2 = q11EdgeS001G038082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge8 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (-953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F02AtanH4 = N3.frac (13289600869488349311548447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_daf2327b4b8ade9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-953682919174623357721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-953682919174623357721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH5) = N3.frac (-953682919174623357721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-953682919174623357721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289600869488349311548447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH5)) = N3.frac (13289600869488349311548447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289600869488349311548447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289600869488349311548447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH5)) = q11EdgeS001G038082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F02AtanDown ^ 2) 4 1 q11EdgeS001G038082F02AtanH5 q11EdgeS001G038082F02AtanH4 q11EdgeS001G038082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_95307bdc4c4ccca0 : q11EdgeS001G038082F02AtanH3 = N3.frac (144599943638296234070023080458905375095179000689615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanH3_exact : hsum (-q11EdgeS001G038082F02AtanDown ^ 2) 3 3 = q11EdgeS001G038082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge8 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (-953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F02AtanH3 = N3.frac (144599943638296234070023080458905375095179000689615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_95307bdc4c4ccca0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F02AtanH4 = N3.frac (13289600869488349311548447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_daf2327b4b8ade9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-953682919174623357721 : Int) * (13289600869488349311548447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-12674065351879261734531140000949121536903009287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH4) = N3.frac (-12674065351879261734531140000949121536903009287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-12674065351879261734531140000949121536903009287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144599943638296234070023080458905375095179000689615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH4)) = N3.frac (144599943638296234070023080458905375095179000689615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144599943638296234070023080458905375095179000689615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144599943638296234070023080458905375095179000689615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH4)) = q11EdgeS001G038082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F02AtanDown ^ 2) 3 2 q11EdgeS001G038082F02AtanH4 q11EdgeS001G038082F02AtanH3 q11EdgeS001G038082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_daeca1ab61b0c5a0 : q11EdgeS001G038082F02AtanH2 = N3.frac (1223735503409613058599330200498410543839410030483001387112042422766611667693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanH2_exact : hsum (-q11EdgeS001G038082F02AtanDown ^ 2) 2 4 = q11EdgeS001G038082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge8 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (-953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F02AtanH2 = N3.frac (1223735503409613058599330200498410543839410030483001387112042422766611667693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_daeca1ab61b0c5a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F02AtanH3 = N3.frac (144599943638296234070023080458905375095179000689615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_95307bdc4c4ccca0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-953682919174623357721 : Int) * (144599943638296234070023080458905375095179000689615 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-137902496361456360378993503286397525807262010360510173246134945834767415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH3) = N3.frac (-137902496361456360378993503286397525807262010360510173246134945834767415) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-137902496361456360378993503286397525807262010360510173246134945834767415 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223735503409613058599330200498410543839410030483001387112042422766611667693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH3)) = N3.frac (1223735503409613058599330200498410543839410030483001387112042422766611667693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223735503409613058599330200498410543839410030483001387112042422766611667693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223735503409613058599330200498410543839410030483001387112042422766611667693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH3)) = q11EdgeS001G038082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F02AtanDown ^ 2) 2 3 q11EdgeS001G038082F02AtanH3 q11EdgeS001G038082F02AtanH2 q11EdgeS001G038082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_24b866c3f1c89078 : q11EdgeS001G038082F02AtanH1 = N3.frac (2465897970841461838129296758472454529171001944699936254095560366771236483622557215496911563293937627) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanH1_exact : hsum (-q11EdgeS001G038082F02AtanDown ^ 2) 1 5 = q11EdgeS001G038082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge8 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (-953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F02AtanH1 = N3.frac (2465897970841461838129296758472454529171001944699936254095560366771236483622557215496911563293937627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_24b866c3f1c89078
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F02AtanH2 = N3.frac (1223735503409613058599330200498410543839410030483001387112042422766611667693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_daeca1ab61b0c5a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-953682919174623357721 : Int) * (1223735503409613058599330200498410543839410030483001387112042422766611667693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1167055647189307036953312153378163195121778621997695193272690263427299654082619779609647117807653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH2) = N3.frac (-1167055647189307036953312153378163195121778621997695193272690263427299654082619779609647117807653) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1167055647189307036953312153378163195121778621997695193272690263427299654082619779609647117807653 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465897970841461838129296758472454529171001944699936254095560366771236483622557215496911563293937627 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH2)) = N3.frac (2465897970841461838129296758472454529171001944699936254095560366771236483622557215496911563293937627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465897970841461838129296758472454529171001944699936254095560366771236483622557215496911563293937627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465897970841461838129296758472454529171001944699936254095560366771236483622557215496911563293937627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH2)) = q11EdgeS001G038082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F02AtanDown ^ 2) 1 4 q11EdgeS001G038082F02AtanH2 q11EdgeS001G038082F02AtanH1 q11EdgeS001G038082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c4d42e7202988c28 : q11EdgeS001G038082F02AtanH0 = N3.frac (8945144142795919397562279941140460673750651099203711025670145567069316081084169639741948434493924063361595419069259781679773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanH0_exact : hsum (-q11EdgeS001G038082F02AtanDown ^ 2) 0 6 = q11EdgeS001G038082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge8 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (-953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F02AtanH0 = N3.frac (8945144142795919397562279941140460673750651099203711025670145567069316081084169639741948434493924063361595419069259781679773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4d42e7202988c28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F02AtanH1 = N3.frac (2465897970841461838129296758472454529171001944699936254095560366771236483622557215496911563293937627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_24b866c3f1c89078
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-953682919174623357721 : Int) * (2465897970841461838129296758472454529171001944699936254095560366771236483622557215496911563293937627 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2351684775218865595479989849975470801779472949548446288089103344027929204185099649772714621753522563809071816310282868067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH1) = N3.frac (-2351684775218865595479989849975470801779472949548446288089103344027929204185099649772714621753522563809071816310282868067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2351684775218865595479989849975470801779472949548446288089103344027929204185099649772714621753522563809071816310282868067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945144142795919397562279941140460673750651099203711025670145567069316081084169639741948434493924063361595419069259781679773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH1)) = N3.frac (8945144142795919397562279941140460673750651099203711025670145567069316081084169639741948434493924063361595419069259781679773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945144142795919397562279941140460673750651099203711025670145567069316081084169639741948434493924063361595419069259781679773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945144142795919397562279941140460673750651099203711025670145567069316081084169639741948434493924063361595419069259781679773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082F02AtanDown ^ 2)) * q11EdgeS001G038082F02AtanH1)) = q11EdgeS001G038082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F02AtanDown ^ 2) 0 5 q11EdgeS001G038082F02AtanH1 q11EdgeS001G038082F02AtanH0 q11EdgeS001G038082F02AtanH1_exact hBridge33
theorem q11EdgeS001G038082F02AtanP0_exact : (q11EdgeS001G038082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G038082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58bba9cd5bedbbdc : q11EdgeS001G038082F02AtanP1 = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanP1_exact : (q11EdgeS001G038082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G038082F02AtanP1 = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58bba9cd5bedbbdc
  have hBridge2 : q11EdgeS001G038082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge10 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (953682919174623357721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F02AtanP0 * (q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (953682919174623357721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (953682919174623357721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F02AtanP0 * (q11EdgeS001G038082F02AtanDown ^ 2)) = q11EdgeS001G038082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F02AtanDown ^ 2) 0 q11EdgeS001G038082F02AtanP0 q11EdgeS001G038082F02AtanP1 q11EdgeS001G038082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_abe4ae614b6e39fd : q11EdgeS001G038082F02AtanP2 = N3.frac (909511110325431188064382252259756330313841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanP2_exact : (q11EdgeS001G038082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G038082F02AtanP2 = N3.frac (909511110325431188064382252259756330313841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_abe4ae614b6e39fd
  have hBridge2 : q11EdgeS001G038082F02AtanP1 = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58bba9cd5bedbbdc
  have hBridge3 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge10 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (953682919174623357721 : Int) * (953682919174623357721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (909511110325431188064382252259756330313841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F02AtanP1 * (q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (909511110325431188064382252259756330313841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (909511110325431188064382252259756330313841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (909511110325431188064382252259756330313841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F02AtanP1 * (q11EdgeS001G038082F02AtanDown ^ 2)) = q11EdgeS001G038082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F02AtanDown ^ 2) 1 q11EdgeS001G038082F02AtanP1 q11EdgeS001G038082F02AtanP2 q11EdgeS001G038082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a80d95106ea0f9ad : q11EdgeS001G038082F02AtanP3 = N3.frac (867385210716910139336459693343815410937671161262567093140516361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanP3_exact : (q11EdgeS001G038082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G038082F02AtanP3 = N3.frac (867385210716910139336459693343815410937671161262567093140516361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a80d95106ea0f9ad
  have hBridge2 : q11EdgeS001G038082F02AtanP2 = N3.frac (909511110325431188064382252259756330313841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_abe4ae614b6e39fd
  have hBridge3 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge10 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (909511110325431188064382252259756330313841 : Int) * (953682919174623357721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (867385210716910139336459693343815410937671161262567093140516361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F02AtanP2 * (q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (867385210716910139336459693343815410937671161262567093140516361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (867385210716910139336459693343815410937671161262567093140516361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (867385210716910139336459693343815410937671161262567093140516361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F02AtanP2 * (q11EdgeS001G038082F02AtanDown ^ 2)) = q11EdgeS001G038082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F02AtanDown ^ 2) 2 q11EdgeS001G038082F02AtanP2 q11EdgeS001G038082F02AtanP3 q11EdgeS001G038082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a45136b7d5a89e99 : q11EdgeS001G038082F02AtanP4 = N3.frac (827210459805398662276015565599137306308697801282166278047411251837977272825556173281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanP4_exact : (q11EdgeS001G038082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G038082F02AtanP4 = N3.frac (827210459805398662276015565599137306308697801282166278047411251837977272825556173281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a45136b7d5a89e99
  have hBridge2 : q11EdgeS001G038082F02AtanP3 = N3.frac (867385210716910139336459693343815410937671161262567093140516361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a80d95106ea0f9ad
  have hBridge3 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge10 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (867385210716910139336459693343815410937671161262567093140516361 : Int) * (953682919174623357721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (827210459805398662276015565599137306308697801282166278047411251837977272825556173281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F02AtanP3 * (q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (827210459805398662276015565599137306308697801282166278047411251837977272825556173281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (827210459805398662276015565599137306308697801282166278047411251837977272825556173281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (827210459805398662276015565599137306308697801282166278047411251837977272825556173281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F02AtanP3 * (q11EdgeS001G038082F02AtanDown ^ 2)) = q11EdgeS001G038082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F02AtanDown ^ 2) 3 q11EdgeS001G038082F02AtanP3 q11EdgeS001G038082F02AtanP4 q11EdgeS001G038082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_94fdc1cd6a270435 : q11EdgeS001G038082F02AtanP5 = N3.frac (788896486078995036231236730939660784312458329744198364898602677475562525031639313178778995316627925252601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanP5_exact : (q11EdgeS001G038082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G038082F02AtanP5 = N3.frac (788896486078995036231236730939660784312458329744198364898602677475562525031639313178778995316627925252601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94fdc1cd6a270435
  have hBridge2 : q11EdgeS001G038082F02AtanP4 = N3.frac (827210459805398662276015565599137306308697801282166278047411251837977272825556173281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a45136b7d5a89e99
  have hBridge3 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge10 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (827210459805398662276015565599137306308697801282166278047411251837977272825556173281 : Int) * (953682919174623357721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (788896486078995036231236730939660784312458329744198364898602677475562525031639313178778995316627925252601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F02AtanP4 * (q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (788896486078995036231236730939660784312458329744198364898602677475562525031639313178778995316627925252601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (788896486078995036231236730939660784312458329744198364898602677475562525031639313178778995316627925252601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (788896486078995036231236730939660784312458329744198364898602677475562525031639313178778995316627925252601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F02AtanP4 * (q11EdgeS001G038082F02AtanDown ^ 2)) = q11EdgeS001G038082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F02AtanDown ^ 2) 4 q11EdgeS001G038082F02AtanP4 q11EdgeS001G038082F02AtanP5 q11EdgeS001G038082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_88660e826bcdb8c3 : q11EdgeS001G038082F02AtanP6 = N3.frac (752357103770418604032928851418543916994045681581701455903353865974182005281047891591795089737713723116990835873161993708682321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanP6_exact : (q11EdgeS001G038082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G038082F02AtanP6 = N3.frac (752357103770418604032928851418543916994045681581701455903353865974182005281047891591795089737713723116990835873161993708682321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88660e826bcdb8c3
  have hBridge2 : q11EdgeS001G038082F02AtanP5 = N3.frac (788896486078995036231236730939660784312458329744198364898602677475562525031639313178778995316627925252601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94fdc1cd6a270435
  have hBridge3 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30881757061 : Int) * (30881757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (953682919174623357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F02AtanDown ^ 2) = (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanDown) := pow_two q11EdgeS001G038082F02AtanDown
  have hBridge10 : (q11EdgeS001G038082F02AtanDown ^ 2) = N3.frac (953682919174623357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (788896486078995036231236730939660784312458329744198364898602677475562525031639313178778995316627925252601 : Int) * (953682919174623357721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (752357103770418604032928851418543916994045681581701455903353865974182005281047891591795089737713723116990835873161993708682321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F02AtanP5 * (q11EdgeS001G038082F02AtanDown ^ 2)) = N3.frac (752357103770418604032928851418543916994045681581701455903353865974182005281047891591795089737713723116990835873161993708682321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (752357103770418604032928851418543916994045681581701455903353865974182005281047891591795089737713723116990835873161993708682321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (752357103770418604032928851418543916994045681581701455903353865974182005281047891591795089737713723116990835873161993708682321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F02AtanP5 * (q11EdgeS001G038082F02AtanDown ^ 2)) = q11EdgeS001G038082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F02AtanDown ^ 2) 5 q11EdgeS001G038082F02AtanP5 q11EdgeS001G038082F02AtanP6 q11EdgeS001G038082F02AtanP5_exact hBridge19
def q11EdgeS001G038082F02AtanSeries : QI := ⟨((4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899 : Rat) / (45045 * 2 ^ 520)), ((4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G038082F02AtanShifted : QI := ⟨((4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899 : Rat) / (45045 * 2 ^ 520)), ((4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G038082F02AtanPositive : QI := ⟨((4549468476154020589661325394448407534273682866624809604168733834986122099745511016081439195221074747965405312253190504635031179407277335192575886721341382259003437651263186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4549468476156702687370658018388402515666909657033159009450709320259755763172683179443459461460254885807403607494205743343037411206808335288181275552308807191399248594121562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G038082F02AtanValue : QI := ⟨((848117592909 : Rat) / 549755813888), ((424058796455 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_86b4bf2412c3210d : q11EdgeS001G038082F02AtanSeries.lo = N3.frac (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0696ff527061e482 : q11EdgeS001G038082F02AtanSeries.hi = N3.frac (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanSeries_exact : atser q11EdgeS001G038082F02AtanRatio = q11EdgeS001G038082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082F02AtanRatio q11EdgeS001G038082F02AtanDown q11EdgeS001G038082F02AtanUp q11EdgeS001G038082F02AtanH0 q11EdgeS001G038082F02AtanP6 q11EdgeS001G038082F02AtanSeries
    q11EdgeS001G038082F02AtanDown_exact q11EdgeS001G038082F02AtanUp_exact q11EdgeS001G038082F02AtanH0_exact q11EdgeS001G038082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F02AtanDown = N3.frac (30881757061) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082F02AtanUp = N3.frac (15440878531) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082F02AtanH0 = N3.frac (8945144142795919397562279941140460673750651099203711025670145567069316081084169639741948434493924063361595419069259781679773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4d42e7202988c28
  have hBridge7 : q11EdgeS001G038082F02AtanP6 = N3.frac (752357103770418604032928851418543916994045681581701455903353865974182005281047891591795089737713723116990835873161993708682321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88660e826bcdb8c3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30881757061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30881757061 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (30881757061 : Int) * (8945144142795919397562279941140460673750651099203711025670145567069316081084169639741948434493924063361595419069259781679773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (276241768293450676137655804759573085804391986936181614444392570122740700963461904307422742284830635405314760729067367310932648283627153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanH0) = N3.frac (276241768293450676137655804759573085804391986936181614444392570122740700963461904307422742284830635405314760729067367310932648283627153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30881757061 : Int) * (752357103770418604032928851418543916994045681581701455903353865974182005281047891591795089737713723116990835873161993708682321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23234109301755634448019663633805238474969468122142266584237378384129842785287140015644080542172769406864730674798312499609937843547618581 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanP6) = N3.frac (23234109301755634448019663633805238474969468122142266584237378384129842785287140015644080542172769406864730674798312499609937843547618581) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23234109301755634448019663633805238474969468122142266584237378384129842785287140015644080542172769406864730674798312499609937843547618581 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23234109301755634448019663633805238474969468122142266584237378384129842785287140015644080542172769406864730674798312499609937843547618581 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanP6) / (13 : Rat)) = N3.frac (23234109301755634448019663633805238474969468122142266584237378384129842785287140015644080542172769406864730674798312499609937843547618581) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((276241768293450676137655804759573085804391986936181614444392570122740700963461904307422742284830635405314760729067367310932648283627153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23234109301755634448019663633805238474969468122142266584237378384129842785287140015644080542172769406864730674798312499609937843547618581 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanH0) - ((q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanP6) / (13 : Rat))) = N3.frac (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((276241768293450676137655804759573085804391986936181614444392570122740700963461904307422742284830635405314760729067367310932648283627153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23234109301755634448019663633805238474969468122142266584237378384129842785287140015644080542172769406864730674798312499609937843547618581 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4341425479897406433748674808806627543588271969073574845259336296519812982280004370951520281388567860183799364074279329721518638062453011326996257514996533543229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanH0) + ((q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanP6) / (13 : Rat))) = N3.frac (4341425479897406433748674808806627543588271969073574845259336296519812982280004370951520281388567860183799364074279329721518638062453011326996257514996533543229) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15440878531 : Int) * 1099511627776 - (30881757061 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G038082F02AtanUp - q11EdgeS001G038082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4341425479897406433748674808806627543588271969073574845259336296519812982280004370951520281388567860183799364074279329721518638062453011326996257514996533543229 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanH0) + ((q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G038082F02AtanUp - q11EdgeS001G038082F02AtanDown)) = N3.frac (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082F02AtanSeries.lo = N3.frac (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86b4bf2412c3210d
  have hBridge52 : q11EdgeS001G038082F02AtanSeries.hi = N3.frac (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0696ff527061e482
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanH0) - ((q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanP6) / (13 : Rat))) = q11EdgeS001G038082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanH0) + ((q11EdgeS001G038082F02AtanDown * q11EdgeS001G038082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G038082F02AtanUp - q11EdgeS001G038082F02AtanDown)) = q11EdgeS001G038082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f616cce0488c7617 : q11EdgeS001G038082F02AtanShifted.lo = N3.frac (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee054359459ea71d : q11EdgeS001G038082F02AtanShifted.hi = N3.frac (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanShifted_exact : atanS q11EdgeS001G038082F02AtanReduced = q11EdgeS001G038082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082F02AtanReduced q11EdgeS001G038082F02AtanRatio q11EdgeS001G038082F02AtanIndex q11EdgeS001G038082F02AtanSeries q11EdgeS001G038082F02AtanShifted
    q11EdgeS001G038082F02AtanIndex_exact q11EdgeS001G038082F02AtanRatio_exact q11EdgeS001G038082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F02AtanSeries.lo = N3.frac (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86b4bf2412c3210d
  have hBridge5 : q11EdgeS001G038082F02AtanSeries.hi = N3.frac (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0696ff527061e482
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082F02AtanSeries.lo) = N3.frac (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082F02AtanSeries.hi) = N3.frac (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082F02AtanShifted.lo = N3.frac (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f616cce0488c7617
  have hBridge17 : q11EdgeS001G038082F02AtanShifted.hi = N3.frac (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee054359459ea71d
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082F02AtanSeries.lo) = q11EdgeS001G038082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082F02AtanSeries.hi) = q11EdgeS001G038082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9eccc44f00821cfd : q11EdgeS001G038082F02AtanPositive.lo = N3.frac (4549468476154020589661325394448407534273682866624809604168733834986122099745511016081439195221074747965405312253190504635031179407277335192575886721341382259003437651263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a279101c03b402fc : q11EdgeS001G038082F02AtanPositive.hi = N3.frac (4549468476156702687370658018388402515666909657033159009450709320259755763172683179443459461460254885807403607494205743343037411206808335288181275552308807191399248594121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F02AtanPositive_exact : atanP q11EdgeS001G038082F02AtanMagnitude = q11EdgeS001G038082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082F02AtanMagnitude q11EdgeS001G038082F02AtanReduced q11EdgeS001G038082F02AtanShifted q11EdgeS001G038082F02AtanPositive
    q11EdgeS001G038082F02AtanReduced_exact q11EdgeS001G038082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F02AtanMagnitude = N3.frac (6143673590596441020941) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (1 : Int) * 172556097175000000000 < (6143673590596441020941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5971117493421441020940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082F02AtanShifted.lo = N3.frac (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f616cce0488c7617
  have hBridge24 : q11EdgeS001G038082F02AtanShifted.hi = N3.frac (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee054359459ea71d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4341425480038025597197658678869211590804305145316020448595679922010263707526329240926656623746887048596294359915173733833882399390778465391469798326618374521149 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4549468476154020589661325394448407534273682866624809604168733834986122099745511016081439195221074747965405312253190504635031179407277335192575886721341382259003437651263186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082F02AtanShifted.hi) = N3.frac (4549468476154020589661325394448407534273682866624809604168733834986122099745511016081439195221074747965405312253190504635031179407277335192575886721341382259003437651263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4341425479897406433587662431345460996863495700091304542627797882433367074851239338749500470886527979875385885917022037731946054486100705704699388259211536776899 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4549468476156702687370658018388402515666909657033159009450709320259755763172683179443459461460254885807403607494205743343037411206808335288181275552308807191399248594121562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082F02AtanShifted.lo) = N3.frac (4549468476156702687370658018388402515666909657033159009450709320259755763172683179443459461460254885807403607494205743343037411206808335288181275552308807191399248594121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082F02AtanPositive.lo = N3.frac (4549468476154020589661325394448407534273682866624809604168733834986122099745511016081439195221074747965405312253190504635031179407277335192575886721341382259003437651263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9eccc44f00821cfd
  have hBridge46 : q11EdgeS001G038082F02AtanPositive.hi = N3.frac (4549468476156702687370658018388402515666909657033159009450709320259755763172683179443459461460254885807403607494205743343037411206808335288181275552308807191399248594121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a279101c03b402fc
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4549468476154020589661325394448407534273682866624809604168733834986122099745511016081439195221074747965405312253190504635031179407277335192575886721341382259003437651263186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4549468476154020589661325394448407534273682866624809604168733834986122099745511016081439195221074747965405312253190504635031179407277335192575886721341382259003437651263186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082F02AtanShifted.hi) = q11EdgeS001G038082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4549468476156702687370658018388402515666909657033159009450709320259755763172683179443459461460254885807403607494205743343037411206808335288181275552308807191399248594121562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4549468476156702687370658018388402515666909657033159009450709320259755763172683179443459461460254885807403607494205743343037411206808335288181275552308807191399248594121562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082F02AtanShifted.lo) = q11EdgeS001G038082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082F02AtanValue_exact : atanI q11EdgeS001G038082F02AtanArgument = q11EdgeS001G038082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082F02AtanArgument q11EdgeS001G038082F02AtanMagnitude q11EdgeS001G038082F02AtanPositive q11EdgeS001G038082F02AtanValue
    q11EdgeS001G038082F02AtanMagnitude_exact q11EdgeS001G038082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F02AtanArgument = N3.frac (6143673590596441020941) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (0 : Int) * 172556097175000000000 ≤ (6143673590596441020941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6143673590596441020941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082F02AtanPositive.lo = N3.frac (4549468476154020589661325394448407534273682866624809604168733834986122099745511016081439195221074747965405312253190504635031179407277335192575886721341382259003437651263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9eccc44f00821cfd
  have hBridge10 : q11EdgeS001G038082F02AtanPositive.hi = N3.frac (4549468476156702687370658018388402515666909657033159009450709320259755763172683179443459461460254885807403607494205743343037411206808335288181275552308807191399248594121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a279101c03b402fc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1696235185818 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4549468476154020589661325394448407534273682866624809604168733834986122099745511016081439195221074747965405312253190504635031179407277335192575886721341382259003437651263186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2622406626507294700494360736602066176575902864841903491203333080059535475493230522050167029450362054683578208303838492397657923754240185078592874317703952320112748749737951232 rfl
  have hInt13 : (4549468476154020589661325394448407534273682866624809604168733834986122099745511016081439195221074747965405312253190504635031179407277335192575886721341382259003437651263186807 : Int) * 1099511627776 < ((1696235185818 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 326590972146339510200521861269917899656069954438293577642164113458271461687740784444170996726045000493655605426680375574545902667947965523150796187564886079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G038082F02AtanPositive.lo) = N3.frac (1696235185818) 1099511627776 := root129_rdn_cert (1696235185818 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1696235185820 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4549468476156702687370658018388402515666909657033159009450709320259755763172683179443459461460254885807403607494205743343037411206808335288181275552308807191399248594121562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2622406646096254744684626679667702763360168388508104508498301935661912705082550924097680109617556496572043745234454713879757725824344732171252308062039959225878453218101428223 rfl
  have hInt17 : (4549468476156702687370658018388402515666909657033159009450709320259755763172683179443459461460254885807403607494205743343037411206808335288181275552308807191399248594121562249 : Int) * 1099511627776 ≤ (1696235185820 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 326590952557379466010255918204281312871804430772092560347195257855894232098420382396657916558850558605190068496064154092446100597843418430491362443228879174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G038082F02AtanPositive.hi) = N3.frac (1696235185820) 1099511627776 := root129_rup_cert (1696235185820 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082F02AtanValue.lo = N3.frac (848117592909) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G038082F02AtanValue.hi = N3.frac (424058796455) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696235185818 : Int) * 549755813888 = (848117592909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082F02AtanPositive.lo) = q11EdgeS001G038082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696235185820 : Int) * 274877906944 = (424058796455 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082F02AtanPositive.hi) = q11EdgeS001G038082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082F02 : EV := ⟨⟨((1702504289703 : Rat) / 549755813888), ((425626072441 : Rat) / 137438953472)⟩, ⟨((3494349789031 : Rat) / 2199023255552), ((436793723635 : Rat) / 274877906944)⟩, ⟨((848117592909 : Rat) / 549755813888), ((424058796455 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G038082F02AtU_exact : edge q11EdgeS001G038082F02U q11EdgeS001G038082Y = q11EdgeS001G038082F02 := by
  refine q11Edge082_exact q11EdgeS001G038082F02U q11EdgeS001G038082Y q11EdgeS001G038082F02LogArgument q11EdgeS001G038082F02AtanArgument q11EdgeS001G038082F02LogValue q11EdgeS001G038082F02AtanValue q11EdgeS001G038082F02
    q11EdgeS001G038082F02LogArgument_exact q11EdgeS001G038082F02AtanArgument_exact q11EdgeS001G038082F02LogValue_exact q11EdgeS001G038082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F02U = N3.frac (6143673590596441020941) (1254542340027424045000) := rfl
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
  have hInt18 : (0 : Int) * 1254542340027424045000 ≤ (6143673590596441020941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6143673590596441020941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082F02LogValue.lo = N3.frac (3494349789031) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G038082F02LogValue.hi = N3.frac (436793723635) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3494349789031 : Int) * (2199023255552 : Int) = (3494349789031 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.lo) = N3.frac (3494349789031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (436793723635 : Int) * (274877906944 : Int) = (436793723635 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.hi) = N3.frac (436793723635) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082F02AtanValue.lo = N3.frac (848117592909) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G038082F02AtanValue.hi = N3.frac (424058796455) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3494349789031 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1295326533479 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.lo) - (1 : Rat)) = N3.frac (1295326533479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6143673590596441020941 : Int) * (1295326533479 : Int) * (2758767780794930184396304547840000 : Int) = (7958063414933768999690181176583739 : Int) * 1254542340027424045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.lo) - (1 : Rat))) = N3.frac (7958063414933768999690181176583739) (2758767780794930184396304547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (848117592909 : Int) * (2155287328746039206559612928 : Int) = (457337068055726546662734375 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082F02AtanValue.lo) = N3.frac (457337068055726546662734375) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (212212906214994629568946503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7958063414933768999690181176583739 : Int) * 2155287328746039206559612928 + (457337068055726546662734375 : Int) * 2758767780794930184396304547840000) * (212212906214994629568946503680000 : Int) = (657188835541930690724498552044903 : Int) * 2758767780794930184396304547840000 * 2155287328746039206559612928 := rfl
  have hBridge57 : ((q11EdgeS001G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F02AtanValue.lo)) = N3.frac (657188835541930690724498552044903) (212212906214994629568946503680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((436793723635 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (161915816691 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.hi) - (1 : Rat)) = N3.frac (161915816691) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6143673590596441020941 : Int) * (161915816691 : Int) * (344845972599366273049538068480000 : Int) = (994757926904351125703675848326231 : Int) * 1254542340027424045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.hi) - (1 : Rat))) = N3.frac (994757926904351125703675848326231) (344845972599366273049538068480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077643664373019603279806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (424058796455 : Int) * (1077643664373019603279806464 : Int) = (228668534028132892233203125 : Int) * 250908468005484809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082F02AtanValue.hi) = N3.frac (228668534028132892233203125) (1077643664373019603279806464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077643664373019603279806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((994757926904351125703675848326231 : Int) * 1077643664373019603279806464 + (228668534028132892233203125 : Int) * 344845972599366273049538068480000) * (344845972599366273049538068480000 : Int) = (1067931857793353651218300848326231 : Int) * 344845972599366273049538068480000 * 1077643664373019603279806464 := rfl
  have hBridge77 : ((q11EdgeS001G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F02AtanValue.hi)) = N3.frac (1067931857793353651218300848326231) (344845972599366273049538068480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (212212906214994629568946503680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3405008579406 : Int) * 212212906214994629568946503680000 ≤ (657188835541930690724498552044903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184604815787691092798999759945728 rfl
  have hInt80 : (657188835541930690724498552044903 : Int) * 1099511627776 < ((3405008579406 : Int)+1) * 212212906214994629568946503680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27608090427303536769946743734271 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F02AtanValue.lo))) = N3.frac (3405008579406) 1099511627776 := root129_rdn_cert (3405008579406 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344845972599366273049538068480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3405008579528 : Int)-1) * 344845972599366273049538068480000 < (1067931857793353651218300848326231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43107228267290205459879880032255 rfl
  have hInt84 : (1067931857793353651218300848326231 : Int) * 1099511627776 ≤ (3405008579528 : Int) * 344845972599366273049538068480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 301738744332076067589658188447744 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F02AtanValue.hi))) = N3.frac (3405008579528) 1099511627776 := root129_rup_cert (3405008579528 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082F02.g.lo = N3.frac (1702504289703) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3405008579406 : Int) * 549755813888 = (1702504289703 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F02AtanValue.lo))) = q11EdgeS001G038082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082F02.g.hi = N3.frac (425626072441) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3405008579528 : Int) * 137438953472 = (425626072441 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F02AtanValue.hi))) = q11EdgeS001G038082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082F02.l.lo = N3.frac (3494349789031) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3494349789031 : Int) * 2199023255552 = (3494349789031 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.lo) = q11EdgeS001G038082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082F02.l.hi = N3.frac (436793723635) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (436793723635 : Int) * 274877906944 = (436793723635 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F02LogValue.hi) = q11EdgeS001G038082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082F02.a.lo = N3.frac (848117592909) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848117592909 : Int) * 549755813888 = (848117592909 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G038082F02AtanValue.lo = q11EdgeS001G038082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082F02.a.hi = N3.frac (424058796455) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (424058796455 : Int) * 274877906944 = (424058796455 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G038082F02AtanValue.hi = q11EdgeS001G038082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082F02_exact : edge (q11EdgeS001G038082X + frequencyEdge 2) q11EdgeS001G038082Y = q11EdgeS001G038082F02 := by
  rw [q11EdgeS001G038082F02U_exact]
  exact q11EdgeS001G038082F02AtU_exact

end Li2Lean.P0.Q11Data
end
