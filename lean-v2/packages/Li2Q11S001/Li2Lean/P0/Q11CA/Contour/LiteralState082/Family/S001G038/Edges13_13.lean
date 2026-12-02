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
def q11EdgeS001G038082F04U : Rat := ((8652758270651289110941 : Rat) / 1254542340027424045000)
def q11EdgeS001G038082F04LogArgument : Rat := ((74900001296996555425116172970170318205905481 : Rat) / 1573876482921484851173882678244162025000000)
def q11EdgeS001G038082F04AtanArgument : Rat := ((8652758270651289110941 : Rat) / 172556097175000000000)
theorem q11EdgeS001G038082F04U_exact : q11EdgeS001G038082X + frequencyEdge 4 = q11EdgeS001G038082F04U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 2 + (9 : Int) * 1254542340027424045000) * (1254542340027424045000 : Int) = (8652758270651289110941 : Int) * 1254542340027424045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G038082X + frequencyEdge 4) = N3.frac (8652758270651289110941) (1254542340027424045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082F04U = N3.frac (8652758270651289110941) (1254542340027424045000) := rfl
  have hInt9 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8652758270651289110941 : Int) * 1254542340027424045000 = (8652758270651289110941 : Int) * 1254542340027424045000 := rfl
  have hBridge12 : (q11EdgeS001G038082X + frequencyEdge 4) = q11EdgeS001G038082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082F04LogArgument_exact : q11EdgeS001G038082F04U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082F04LogArgument := by
  have hBridge1 : q11EdgeS001G038082F04U = N3.frac (8652758270651289110941) (1254542340027424045000) := rfl
  have hInt2 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8652758270651289110941 : Int) * (8652758270651289110941 : Int) * (1573876482921484851173882678244162025000000 : Int) = (74870225690324287382135547970170318205905481 : Int) * 1254542340027424045000 * 1254542340027424045000 := rfl
  have hBridge6 : (q11EdgeS001G038082F04U * q11EdgeS001G038082F04U) = N3.frac (74870225690324287382135547970170318205905481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04U ^ 2) = (q11EdgeS001G038082F04U * q11EdgeS001G038082F04U) := pow_two q11EdgeS001G038082F04U
  have hBridge8 : (q11EdgeS001G038082F04U ^ 2) = N3.frac (74870225690324287382135547970170318205905481) (1573876482921484851173882678244162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74870225690324287382135547970170318205905481 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 1573876482921484851173882678244162025000000) * (1573876482921484851173882678244162025000000 : Int) = (74900001296996555425116172970170318205905481 : Int) * 1573876482921484851173882678244162025000000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082F04U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (74900001296996555425116172970170318205905481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082F04LogArgument = N3.frac (74900001296996555425116172970170318205905481) (1573876482921484851173882678244162025000000) := rfl
  have hInt23 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74900001296996555425116172970170318205905481 : Int) * 1573876482921484851173882678244162025000000 = (74900001296996555425116172970170318205905481 : Int) * 1573876482921484851173882678244162025000000 := rfl
  have hBridge26 : ((q11EdgeS001G038082F04U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082F04AtanArgument_exact : q11EdgeS001G038082F04U / q11EdgeS001G038082Y = q11EdgeS001G038082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G038082F04U = N3.frac (8652758270651289110941) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8652758270651289110941 : Int) * 250908468005484809 * (172556097175000000000 : Int) = (8652758270651289110941 : Int) * 1254542340027424045000 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082F04U / q11EdgeS001G038082Y) = N3.frac (8652758270651289110941) (172556097175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082F04AtanArgument = N3.frac (8652758270651289110941) (172556097175000000000) := rfl
  have hInt10 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8652758270651289110941 : Int) * 172556097175000000000 = (8652758270651289110941 : Int) * 172556097175000000000 := rfl
  have hBridge13 : (q11EdgeS001G038082F04U / q11EdgeS001G038082Y) = q11EdgeS001G038082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082F04LogK : Int := 6
def q11EdgeS001G038082F04LogDown : Rat := ((408790727267 : Rat) / 549755813888)
def q11EdgeS001G038082F04LogUp : Rat := ((817581454535 : Rat) / 1099511627776)
def q11EdgeS001G038082F04LogY : Rat := ((-140965086621 : Rat) / 958546541155)
theorem q11EdgeS001G038082F04LogK_exact : logRed q11EdgeS001G038082F04LogArgument = q11EdgeS001G038082F04LogK := by
  have hBridge1 : q11EdgeS001G038082F04LogArgument = N3.frac (74900001296996555425116172970170318205905481) (1573876482921484851173882678244162025000000) := rfl
  have hInt2 : (1573876482921484851173882678244162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-583889477668739436189172420175037062107079 : Int) * 74900001296996555425116172970170318205905481 + (27787010676664978375311054284656441333509959 : Int) * 1573876482921484851173882678244162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082F04LogArgument.num = (74900001296996555425116172970170318205905481 : Int) ∧ q11EdgeS001G038082F04LogArgument.den = (1573876482921484851173882678244162025000000 : Nat) := N3.canonical hInt2 (-583889477668739436189172420175037062107079) (27787010676664978375311054284656441333509959) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74900001296996555425116172970170318205905481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74900001296996555425116172970170318205905481 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74900001296996555425116172970170318205905481 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1573876482921484851173882678244162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573876482921484851173882678244162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573876482921484851173882678244162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50364047453487515237564245703813184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74900001296996555425116172970170318205905481 : Int) * 1 * (50364047453487515237564245703813184800000000 : Int) = (74900001296996555425116172970170318205905481 : Int) * 1573876482921484851173882678244162025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082F04LogArgument / pow2z (5 : Int)) = N3.frac (74900001296996555425116172970170318205905481) (50364047453487515237564245703813184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50364047453487515237564245703813184800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50364047453487515237564245703813184799999999 rfl
  have hInt41 : (4 : Int) * 50364047453487515237564245703813184800000000 < (74900001296996555425116172970170318205905481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23243814077039605325091536095258215417716442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G038082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G038082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74900001296996555425116172970170318205905481 : Int) - (Nat.log2 1573876482921484851173882678244162025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G038082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G038082F04LogDown_exact : rdn (q11EdgeS001G038082F04LogArgument / pow2z q11EdgeS001G038082F04LogK) = q11EdgeS001G038082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G038082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G038082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F04LogArgument = N3.frac (74900001296996555425116172970170318205905481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100728094906975030475128491407626369600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74900001296996555425116172970170318205905481 : Int) * 1 * (100728094906975030475128491407626369600000000 : Int) = (74900001296996555425116172970170318205905481 : Int) * 1573876482921484851173882678244162025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F04LogArgument / pow2z q11EdgeS001G038082F04LogK) = N3.frac (74900001296996555425116172970170318205905481) (100728094906975030475128491407626369600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100728094906975030475128491407626369600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817581454534 : Int) * 100728094906975030475128491407626369600000000 ≤ (74900001296996555425116172970170318205905481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1751037459957900743250904553143583910240256 rfl
  have hInt18 : (74900001296996555425116172970170318205905481 : Int) * 1099511627776 < ((817581454534 : Int)+1) * 100728094906975030475128491407626369600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98977057447017129731877586854482785689759743 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082F04LogArgument / pow2z q11EdgeS001G038082F04LogK)) = N3.frac (817581454534) 1099511627776 := root129_rdn_cert (817581454534 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082F04LogDown = N3.frac (408790727267) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817581454534 : Int) * 549755813888 = (408790727267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082F04LogArgument / pow2z q11EdgeS001G038082F04LogK)) = q11EdgeS001G038082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082F04LogUp_exact : rup (q11EdgeS001G038082F04LogArgument / pow2z q11EdgeS001G038082F04LogK) = q11EdgeS001G038082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G038082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G038082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F04LogArgument = N3.frac (74900001296996555425116172970170318205905481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100728094906975030475128491407626369600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74900001296996555425116172970170318205905481 : Int) * 1 * (100728094906975030475128491407626369600000000 : Int) = (74900001296996555425116172970170318205905481 : Int) * 1573876482921484851173882678244162025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F04LogArgument / pow2z q11EdgeS001G038082F04LogK) = N3.frac (74900001296996555425116172970170318205905481) (100728094906975030475128491407626369600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100728094906975030475128491407626369600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817581454535 : Int)-1) * 100728094906975030475128491407626369600000000 < (74900001296996555425116172970170318205905481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1751037459957900743250904553143583910240255 rfl
  have hInt18 : (74900001296996555425116172970170318205905481 : Int) * 1099511627776 ≤ (817581454535 : Int) * 100728094906975030475128491407626369600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98977057447017129731877586854482785689759744 rfl
  have hBridge19 : (rup (q11EdgeS001G038082F04LogArgument / pow2z q11EdgeS001G038082F04LogK)) = N3.frac (817581454535) 1099511627776 := root129_rup_cert (817581454535 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082F04LogUp = N3.frac (817581454535) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817581454535 : Int) * 1099511627776 = (817581454535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082F04LogArgument / pow2z q11EdgeS001G038082F04LogK)) = q11EdgeS001G038082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082F04LogY_exact : logCoordinate q11EdgeS001G038082F04LogDown = q11EdgeS001G038082F04LogY := by
  have hBridge1 : q11EdgeS001G038082F04LogDown = N3.frac (408790727267) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((408790727267 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140965086621 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082F04LogDown - (1 : Rat)) = N3.frac (-140965086621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((408790727267 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958546541155 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082F04LogDown + (1 : Rat)) = N3.frac (958546541155) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140965086621 : Int) * 549755813888 * (958546541155 : Int) = (-140965086621 : Int) * 549755813888 * (958546541155 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082F04LogDown - (1 : Rat)) / (q11EdgeS001G038082F04LogDown + (1 : Rat))) = N3.frac (-140965086621) (958546541155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082F04LogDown = ((q11EdgeS001G038082F04LogDown - (1 : Rat)) / (q11EdgeS001G038082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082F04LogDown = N3.frac (-140965086621) (958546541155) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt23 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140965086621 : Int) * 958546541155 = (-140965086621 : Int) * 958546541155 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082F04LogDown = q11EdgeS001G038082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082F04LogH0 : Rat := ((7255799904758458916235233081129282701992582533708003510238360921872986283294244327512923943442877350581818494892441360676 : Rat) / 7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875)
def q11EdgeS001G038082F04LogH1 : Rat := ((7943007476815031456926789792191506089565771379301782223317703549783433608630039413646863979774283 : Rat) / 23519039155781307677158374692459065515249872409004986974270323570818192167357081580761518887890625)
def q11EdgeS001G038082F04LogH2 : Rat := ((1733295571089384743682587183777919553977320691544999932350013003748561696 : Rat) / 8532413842506098413294675500312792286316027030986807605415159210338921875)
def q11EdgeS001G038082F04LogH3 : Rat := ((1349332825213579944122454008323543125463460232481 : Rat) / 9286359722977107539511234399888287843670119706875)
def q11EdgeS001G038082F04LogH4 : Rat := ((10285766587976949494853044 : Rat) / 90962335684461196764668475)
def q11EdgeS001G038082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082F04LogP1 : Rat := ((19871155646066033197641 : Rat) / 918811471560214108734025)
def q11EdgeS001G038082F04LogP2 : Rat := ((394862826710181989212259142445362695367964881 : Rat) / 844214520270646139955566763626207985788192700625)
def q11EdgeS001G038082F04LogP3 : Rat := ((7846380688403626495699931731939018808432117199520029426207020045721 : Rat) / 775673985682372583026788681846617480574184275544255236855923564576265625)
def q11EdgeS001G038082F04LogP4 : Rat := ((155916651917555210973666775462106289951561394758112955535027748279802891270426743649344161 : Rat) / 712698156235797202338132566438153500462117345727423847705161320327824005071426714568530875390625)
def q11EdgeS001G038082F04LogP5 : Rat := ((3098244058067239632147694627430201252853646709713831766582221685177919142836043921984843191794092190583342324201 : Rat) / 654835241709264212730004254269778539822545875710658150355181293700357262204124270417116792438511979247959011746103515625)
def q11EdgeS001G038082F04LogP6 : Rat := ((61565689907353367626213033116840426953194627766681421821244591370240990513312164247661110114602817837844823418094428071622324930409841 : Rat) / 601670132064377546927897419268377492909676003811297194249552755149181909754397735204163195101489058104624980201532273863065751453457070556640625)
theorem q11EdgeS001G038082F04LogH6_exact : hsum (q11EdgeS001G038082F04LogY ^ 2) 6 0 = q11EdgeS001G038082F04LogH6 := by
  have hBridge1 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt2 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge6 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge8 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082F04LogH5_exact : hsum (q11EdgeS001G038082F04LogY ^ 2) 5 1 = q11EdgeS001G038082F04LogH5 := by
  have hBridge1 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt2 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge6 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge8 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19871155646066033197641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 918811471560214108734025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH6)) = q11EdgeS001G038082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F04LogY ^ 2) 5 0 q11EdgeS001G038082F04LogH6 q11EdgeS001G038082F04LogH5 q11EdgeS001G038082F04LogH6_exact hBridge32
theorem q11EdgeS001G038082F04LogH4_exact : hsum (q11EdgeS001G038082F04LogY ^ 2) 4 2 = q11EdgeS001G038082F04LogH4 := by
  have hBridge1 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt2 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge6 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge8 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F04LogH4 = N3.frac (10285766587976949494853044) (90962335684461196764668475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10106926187162355196074275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19871155646066033197641 : Int) * (1 : Int) * (10106926187162355196074275 : Int) = (19871155646066033197641 : Int) * 918811471560214108734025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH5) = N3.frac (19871155646066033197641) (10106926187162355196074275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10106926187162355196074275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90962335684461196764668475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10106926187162355196074275 + (19871155646066033197641 : Int) * 9) * (90962335684461196764668475 : Int) = (10285766587976949494853044 : Int) * 9 * 10106926187162355196074275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH5)) = N3.frac (10285766587976949494853044) (90962335684461196764668475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90962335684461196764668475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90962335684461196764668475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10285766587976949494853044 : Int) * 90962335684461196764668475 = (10285766587976949494853044 : Int) * 90962335684461196764668475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH5)) = q11EdgeS001G038082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F04LogY ^ 2) 4 1 q11EdgeS001G038082F04LogH5 q11EdgeS001G038082F04LogH4 q11EdgeS001G038082F04LogH5_exact hBridge32
theorem q11EdgeS001G038082F04LogH3_exact : hsum (q11EdgeS001G038082F04LogY ^ 2) 3 3 = q11EdgeS001G038082F04LogH3 := by
  have hBridge1 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt2 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge6 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge8 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F04LogH3 = N3.frac (1349332825213579944122454008323543125463460232481) (9286359722977107539511234399888287843670119706875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F04LogH4 = N3.frac (10285766587976949494853044) (90962335684461196764668475) := rfl
  have hInt19 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90962335684461196764668475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9286359722977107539511234399888287843670119706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19871155646066033197641 : Int) * (10285766587976949494853044 : Int) * (9286359722977107539511234399888287843670119706875 : Int) = (22710007645421724192277665482359147796300274356 : Int) * 918811471560214108734025 * 90962335684461196764668475 := rfl
  have hBridge23 : ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH4) = N3.frac (22710007645421724192277665482359147796300274356) (9286359722977107539511234399888287843670119706875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9286359722977107539511234399888287843670119706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9286359722977107539511234399888287843670119706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9286359722977107539511234399888287843670119706875 + (22710007645421724192277665482359147796300274356 : Int) * 7) * (9286359722977107539511234399888287843670119706875 : Int) = (1349332825213579944122454008323543125463460232481 : Int) * 7 * 9286359722977107539511234399888287843670119706875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH4)) = N3.frac (1349332825213579944122454008323543125463460232481) (9286359722977107539511234399888287843670119706875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9286359722977107539511234399888287843670119706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9286359722977107539511234399888287843670119706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1349332825213579944122454008323543125463460232481 : Int) * 9286359722977107539511234399888287843670119706875 = (1349332825213579944122454008323543125463460232481 : Int) * 9286359722977107539511234399888287843670119706875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH4)) = q11EdgeS001G038082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F04LogY ^ 2) 3 2 q11EdgeS001G038082F04LogH4 q11EdgeS001G038082F04LogH3 q11EdgeS001G038082F04LogH4_exact hBridge32
theorem q11EdgeS001G038082F04LogH2_exact : hsum (q11EdgeS001G038082F04LogY ^ 2) 2 4 = q11EdgeS001G038082F04LogH2 := by
  have hBridge1 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt2 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge6 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge8 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F04LogH2 = N3.frac (1733295571089384743682587183777919553977320691544999932350013003748561696) (8532413842506098413294675500312792286316027030986807605415159210338921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F04LogH3 = N3.frac (1349332825213579944122454008323543125463460232481) (9286359722977107539511234399888287843670119706875) := rfl
  have hInt19 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9286359722977107539511234399888287843670119706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8532413842506098413294675500312792286316027030986807605415159210338921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19871155646066033197641 : Int) * (1349332825213579944122454008323543125463460232481 : Int) * (8532413842506098413294675500312792286316027030986807605415159210338921875 : Int) = (26812802588165061023652083715361096714115285347638411266981161680777321 : Int) * 918811471560214108734025 * 9286359722977107539511234399888287843670119706875 := rfl
  have hBridge23 : ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH3) = N3.frac (26812802588165061023652083715361096714115285347638411266981161680777321) (8532413842506098413294675500312792286316027030986807605415159210338921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8532413842506098413294675500312792286316027030986807605415159210338921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8532413842506098413294675500312792286316027030986807605415159210338921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8532413842506098413294675500312792286316027030986807605415159210338921875 + (26812802588165061023652083715361096714115285347638411266981161680777321 : Int) * 5) * (8532413842506098413294675500312792286316027030986807605415159210338921875 : Int) = (1733295571089384743682587183777919553977320691544999932350013003748561696 : Int) * 5 * 8532413842506098413294675500312792286316027030986807605415159210338921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH3)) = N3.frac (1733295571089384743682587183777919553977320691544999932350013003748561696) (8532413842506098413294675500312792286316027030986807605415159210338921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8532413842506098413294675500312792286316027030986807605415159210338921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8532413842506098413294675500312792286316027030986807605415159210338921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1733295571089384743682587183777919553977320691544999932350013003748561696 : Int) * 8532413842506098413294675500312792286316027030986807605415159210338921875 = (1733295571089384743682587183777919553977320691544999932350013003748561696 : Int) * 8532413842506098413294675500312792286316027030986807605415159210338921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH3)) = q11EdgeS001G038082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F04LogY ^ 2) 2 3 q11EdgeS001G038082F04LogH3 q11EdgeS001G038082F04LogH2 q11EdgeS001G038082F04LogH3_exact hBridge32
theorem q11EdgeS001G038082F04LogH1_exact : hsum (q11EdgeS001G038082F04LogY ^ 2) 1 5 = q11EdgeS001G038082F04LogH1 := by
  have hBridge1 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt2 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge6 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge8 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F04LogH1 = N3.frac (7943007476815031456926789792191506089565771379301782223317703549783433608630039413646863979774283) (23519039155781307677158374692459065515249872409004986974270323570818192167357081580761518887890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F04LogH2 = N3.frac (1733295571089384743682587183777919553977320691544999932350013003748561696) (8532413842506098413294675500312792286316027030986807605415159210338921875) := rfl
  have hInt19 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8532413842506098413294675500312792286316027030986807605415159210338921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7839679718593769225719458230819688505083290803001662324756774523606064055785693860253839629296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19871155646066033197641 : Int) * (1733295571089384743682587183777919553977320691544999932350013003748561696 : Int) * (7839679718593769225719458230819688505083290803001662324756774523606064055785693860253839629296875 : Int) = (34442586073754077069110520457272528160826858766706632853643008725789850948115184464341450159136 : Int) * 918811471560214108734025 * 8532413842506098413294675500312792286316027030986807605415159210338921875 := rfl
  have hBridge23 : ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH2) = N3.frac (34442586073754077069110520457272528160826858766706632853643008725789850948115184464341450159136) (7839679718593769225719458230819688505083290803001662324756774523606064055785693860253839629296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7839679718593769225719458230819688505083290803001662324756774523606064055785693860253839629296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23519039155781307677158374692459065515249872409004986974270323570818192167357081580761518887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7839679718593769225719458230819688505083290803001662324756774523606064055785693860253839629296875 + (34442586073754077069110520457272528160826858766706632853643008725789850948115184464341450159136 : Int) * 3) * (23519039155781307677158374692459065515249872409004986974270323570818192167357081580761518887890625 : Int) = (7943007476815031456926789792191506089565771379301782223317703549783433608630039413646863979774283 : Int) * 3 * 7839679718593769225719458230819688505083290803001662324756774523606064055785693860253839629296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH2)) = N3.frac (7943007476815031456926789792191506089565771379301782223317703549783433608630039413646863979774283) (23519039155781307677158374692459065515249872409004986974270323570818192167357081580761518887890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23519039155781307677158374692459065515249872409004986974270323570818192167357081580761518887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23519039155781307677158374692459065515249872409004986974270323570818192167357081580761518887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7943007476815031456926789792191506089565771379301782223317703549783433608630039413646863979774283 : Int) * 23519039155781307677158374692459065515249872409004986974270323570818192167357081580761518887890625 = (7943007476815031456926789792191506089565771379301782223317703549783433608630039413646863979774283 : Int) * 23519039155781307677158374692459065515249872409004986974270323570818192167357081580761518887890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH2)) = q11EdgeS001G038082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F04LogY ^ 2) 1 4 q11EdgeS001G038082F04LogH2 q11EdgeS001G038082F04LogH1 q11EdgeS001G038082F04LogH2_exact hBridge32
theorem q11EdgeS001G038082F04LogH0_exact : hsum (q11EdgeS001G038082F04LogY ^ 2) 0 6 = q11EdgeS001G038082F04LogH0 := by
  have hBridge1 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt2 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge6 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge8 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F04LogH0 = N3.frac (7255799904758458916235233081129282701992582533708003510238360921872986283294244327512923943442877350581818494892441360676) (7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F04LogH1 = N3.frac (7943007476815031456926789792191506089565771379301782223317703549783433608630039413646863979774283) (23519039155781307677158374692459065515249872409004986974270323570818192167357081580761518887890625) := rfl
  have hInt19 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23519039155781307677158374692459065515249872409004986974270323570818192167357081580761518887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19871155646066033197641 : Int) * (7943007476815031456926789792191506089565771379301782223317703549783433608630039413646863979774283 : Int) * (7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 : Int) = (52612245956552576205186284161718763944577900890763856331366691169056399048877352924639226619245578854269365685302688801 : Int) * 918811471560214108734025 * 23519039155781307677158374692459065515249872409004986974270323570818192167357081580761518887890625 := rfl
  have hBridge23 : ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH1) = N3.frac (52612245956552576205186284161718763944577900890763856331366691169056399048877352924639226619245578854269365685302688801) (7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 + (52612245956552576205186284161718763944577900890763856331366691169056399048877352924639226619245578854269365685302688801 : Int) * 1) * (7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 : Int) = (7255799904758458916235233081129282701992582533708003510238360921872986283294244327512923943442877350581818494892441360676 : Int) * 1 * 7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH1)) = N3.frac (7255799904758458916235233081129282701992582533708003510238360921872986283294244327512923943442877350581818494892441360676) (7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7255799904758458916235233081129282701992582533708003510238360921872986283294244327512923943442877350581818494892441360676 : Int) * 7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 = (7255799904758458916235233081129282701992582533708003510238360921872986283294244327512923943442877350581818494892441360676 : Int) * 7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082F04LogY ^ 2) * q11EdgeS001G038082F04LogH1)) = q11EdgeS001G038082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F04LogY ^ 2) 0 5 q11EdgeS001G038082F04LogH1 q11EdgeS001G038082F04LogH0 q11EdgeS001G038082F04LogH1_exact hBridge32
theorem q11EdgeS001G038082F04LogP0_exact : (q11EdgeS001G038082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082F04LogP0 := by
  have hBridge1 : q11EdgeS001G038082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082F04LogP1_exact : (q11EdgeS001G038082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082F04LogP1 := by
  have hBridge1 : q11EdgeS001G038082F04LogP1 = N3.frac (19871155646066033197641) (918811471560214108734025) := rfl
  have hBridge2 : q11EdgeS001G038082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt4 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge8 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge10 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19871155646066033197641 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 1 * 918811471560214108734025 := rfl
  have hBridge15 : (q11EdgeS001G038082F04LogP0 * (q11EdgeS001G038082F04LogY ^ 2)) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19871155646066033197641 : Int) * 918811471560214108734025 = (19871155646066033197641 : Int) * 918811471560214108734025 := rfl
  have hBridge19 : (q11EdgeS001G038082F04LogP0 * (q11EdgeS001G038082F04LogY ^ 2)) = q11EdgeS001G038082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F04LogY ^ 2) 0 q11EdgeS001G038082F04LogP0 q11EdgeS001G038082F04LogP1 q11EdgeS001G038082F04LogP0_exact hBridge19
theorem q11EdgeS001G038082F04LogP2_exact : (q11EdgeS001G038082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082F04LogP2 := by
  have hBridge1 : q11EdgeS001G038082F04LogP2 = N3.frac (394862826710181989212259142445362695367964881) (844214520270646139955566763626207985788192700625) := rfl
  have hBridge2 : q11EdgeS001G038082F04LogP1 = N3.frac (19871155646066033197641) (918811471560214108734025) := rfl
  have hBridge3 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt4 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge8 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge10 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge9.trans hBridge8
  have hInt11 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (844214520270646139955566763626207985788192700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19871155646066033197641 : Int) * (19871155646066033197641 : Int) * (844214520270646139955566763626207985788192700625 : Int) = (394862826710181989212259142445362695367964881 : Int) * 918811471560214108734025 * 918811471560214108734025 := rfl
  have hBridge15 : (q11EdgeS001G038082F04LogP1 * (q11EdgeS001G038082F04LogY ^ 2)) = N3.frac (394862826710181989212259142445362695367964881) (844214520270646139955566763626207985788192700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (844214520270646139955566763626207985788192700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (844214520270646139955566763626207985788192700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (394862826710181989212259142445362695367964881 : Int) * 844214520270646139955566763626207985788192700625 = (394862826710181989212259142445362695367964881 : Int) * 844214520270646139955566763626207985788192700625 := rfl
  have hBridge19 : (q11EdgeS001G038082F04LogP1 * (q11EdgeS001G038082F04LogY ^ 2)) = q11EdgeS001G038082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F04LogY ^ 2) 1 q11EdgeS001G038082F04LogP1 q11EdgeS001G038082F04LogP2 q11EdgeS001G038082F04LogP1_exact hBridge19
theorem q11EdgeS001G038082F04LogP3_exact : (q11EdgeS001G038082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082F04LogP3 := by
  have hBridge1 : q11EdgeS001G038082F04LogP3 = N3.frac (7846380688403626495699931731939018808432117199520029426207020045721) (775673985682372583026788681846617480574184275544255236855923564576265625) := rfl
  have hBridge2 : q11EdgeS001G038082F04LogP2 = N3.frac (394862826710181989212259142445362695367964881) (844214520270646139955566763626207985788192700625) := rfl
  have hBridge3 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt4 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge8 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge10 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge9.trans hBridge8
  have hInt11 : (844214520270646139955566763626207985788192700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (775673985682372583026788681846617480574184275544255236855923564576265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394862826710181989212259142445362695367964881 : Int) * (19871155646066033197641 : Int) * (775673985682372583026788681846617480574184275544255236855923564576265625 : Int) = (7846380688403626495699931731939018808432117199520029426207020045721 : Int) * 844214520270646139955566763626207985788192700625 * 918811471560214108734025 := rfl
  have hBridge15 : (q11EdgeS001G038082F04LogP2 * (q11EdgeS001G038082F04LogY ^ 2)) = N3.frac (7846380688403626495699931731939018808432117199520029426207020045721) (775673985682372583026788681846617480574184275544255236855923564576265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (775673985682372583026788681846617480574184275544255236855923564576265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (775673985682372583026788681846617480574184275544255236855923564576265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7846380688403626495699931731939018808432117199520029426207020045721 : Int) * 775673985682372583026788681846617480574184275544255236855923564576265625 = (7846380688403626495699931731939018808432117199520029426207020045721 : Int) * 775673985682372583026788681846617480574184275544255236855923564576265625 := rfl
  have hBridge19 : (q11EdgeS001G038082F04LogP2 * (q11EdgeS001G038082F04LogY ^ 2)) = q11EdgeS001G038082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F04LogY ^ 2) 2 q11EdgeS001G038082F04LogP2 q11EdgeS001G038082F04LogP3 q11EdgeS001G038082F04LogP2_exact hBridge19
theorem q11EdgeS001G038082F04LogP4_exact : (q11EdgeS001G038082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082F04LogP4 := by
  have hBridge1 : q11EdgeS001G038082F04LogP4 = N3.frac (155916651917555210973666775462106289951561394758112955535027748279802891270426743649344161) (712698156235797202338132566438153500462117345727423847705161320327824005071426714568530875390625) := rfl
  have hBridge2 : q11EdgeS001G038082F04LogP3 = N3.frac (7846380688403626495699931731939018808432117199520029426207020045721) (775673985682372583026788681846617480574184275544255236855923564576265625) := rfl
  have hBridge3 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt4 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge8 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge10 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge9.trans hBridge8
  have hInt11 : (775673985682372583026788681846617480574184275544255236855923564576265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712698156235797202338132566438153500462117345727423847705161320327824005071426714568530875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7846380688403626495699931731939018808432117199520029426207020045721 : Int) * (19871155646066033197641 : Int) * (712698156235797202338132566438153500462117345727423847705161320327824005071426714568530875390625 : Int) = (155916651917555210973666775462106289951561394758112955535027748279802891270426743649344161 : Int) * 775673985682372583026788681846617480574184275544255236855923564576265625 * 918811471560214108734025 := rfl
  have hBridge15 : (q11EdgeS001G038082F04LogP3 * (q11EdgeS001G038082F04LogY ^ 2)) = N3.frac (155916651917555210973666775462106289951561394758112955535027748279802891270426743649344161) (712698156235797202338132566438153500462117345727423847705161320327824005071426714568530875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712698156235797202338132566438153500462117345727423847705161320327824005071426714568530875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712698156235797202338132566438153500462117345727423847705161320327824005071426714568530875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (155916651917555210973666775462106289951561394758112955535027748279802891270426743649344161 : Int) * 712698156235797202338132566438153500462117345727423847705161320327824005071426714568530875390625 = (155916651917555210973666775462106289951561394758112955535027748279802891270426743649344161 : Int) * 712698156235797202338132566438153500462117345727423847705161320327824005071426714568530875390625 := rfl
  have hBridge19 : (q11EdgeS001G038082F04LogP3 * (q11EdgeS001G038082F04LogY ^ 2)) = q11EdgeS001G038082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F04LogY ^ 2) 3 q11EdgeS001G038082F04LogP3 q11EdgeS001G038082F04LogP4 q11EdgeS001G038082F04LogP3_exact hBridge19
theorem q11EdgeS001G038082F04LogP5_exact : (q11EdgeS001G038082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082F04LogP5 := by
  have hBridge1 : q11EdgeS001G038082F04LogP5 = N3.frac (3098244058067239632147694627430201252853646709713831766582221685177919142836043921984843191794092190583342324201) (654835241709264212730004254269778539822545875710658150355181293700357262204124270417116792438511979247959011746103515625) := rfl
  have hBridge2 : q11EdgeS001G038082F04LogP4 = N3.frac (155916651917555210973666775462106289951561394758112955535027748279802891270426743649344161) (712698156235797202338132566438153500462117345727423847705161320327824005071426714568530875390625) := rfl
  have hBridge3 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt4 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge8 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge10 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge9.trans hBridge8
  have hInt11 : (712698156235797202338132566438153500462117345727423847705161320327824005071426714568530875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (654835241709264212730004254269778539822545875710658150355181293700357262204124270417116792438511979247959011746103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155916651917555210973666775462106289951561394758112955535027748279802891270426743649344161 : Int) * (19871155646066033197641 : Int) * (654835241709264212730004254269778539822545875710658150355181293700357262204124270417116792438511979247959011746103515625 : Int) = (3098244058067239632147694627430201252853646709713831766582221685177919142836043921984843191794092190583342324201 : Int) * 712698156235797202338132566438153500462117345727423847705161320327824005071426714568530875390625 * 918811471560214108734025 := rfl
  have hBridge15 : (q11EdgeS001G038082F04LogP4 * (q11EdgeS001G038082F04LogY ^ 2)) = N3.frac (3098244058067239632147694627430201252853646709713831766582221685177919142836043921984843191794092190583342324201) (654835241709264212730004254269778539822545875710658150355181293700357262204124270417116792438511979247959011746103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (654835241709264212730004254269778539822545875710658150355181293700357262204124270417116792438511979247959011746103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (654835241709264212730004254269778539822545875710658150355181293700357262204124270417116792438511979247959011746103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3098244058067239632147694627430201252853646709713831766582221685177919142836043921984843191794092190583342324201 : Int) * 654835241709264212730004254269778539822545875710658150355181293700357262204124270417116792438511979247959011746103515625 = (3098244058067239632147694627430201252853646709713831766582221685177919142836043921984843191794092190583342324201 : Int) * 654835241709264212730004254269778539822545875710658150355181293700357262204124270417116792438511979247959011746103515625 := rfl
  have hBridge19 : (q11EdgeS001G038082F04LogP4 * (q11EdgeS001G038082F04LogY ^ 2)) = q11EdgeS001G038082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F04LogY ^ 2) 4 q11EdgeS001G038082F04LogP4 q11EdgeS001G038082F04LogP5 q11EdgeS001G038082F04LogP4_exact hBridge19
theorem q11EdgeS001G038082F04LogP6_exact : (q11EdgeS001G038082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082F04LogP6 := by
  have hBridge1 : q11EdgeS001G038082F04LogP6 = N3.frac (61565689907353367626213033116840426953194627766681421821244591370240990513312164247661110114602817837844823418094428071622324930409841) (601670132064377546927897419268377492909676003811297194249552755149181909754397735204163195101489058104624980201532273863065751453457070556640625) := rfl
  have hBridge2 : q11EdgeS001G038082F04LogP5 = N3.frac (3098244058067239632147694627430201252853646709713831766582221685177919142836043921984843191794092190583342324201) (654835241709264212730004254269778539822545875710658150355181293700357262204124270417116792438511979247959011746103515625) := rfl
  have hBridge3 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hInt4 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge8 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge10 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge9.trans hBridge8
  have hInt11 : (654835241709264212730004254269778539822545875710658150355181293700357262204124270417116792438511979247959011746103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (601670132064377546927897419268377492909676003811297194249552755149181909754397735204163195101489058104624980201532273863065751453457070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3098244058067239632147694627430201252853646709713831766582221685177919142836043921984843191794092190583342324201 : Int) * (19871155646066033197641 : Int) * (601670132064377546927897419268377492909676003811297194249552755149181909754397735204163195101489058104624980201532273863065751453457070556640625 : Int) = (61565689907353367626213033116840426953194627766681421821244591370240990513312164247661110114602817837844823418094428071622324930409841 : Int) * 654835241709264212730004254269778539822545875710658150355181293700357262204124270417116792438511979247959011746103515625 * 918811471560214108734025 := rfl
  have hBridge15 : (q11EdgeS001G038082F04LogP5 * (q11EdgeS001G038082F04LogY ^ 2)) = N3.frac (61565689907353367626213033116840426953194627766681421821244591370240990513312164247661110114602817837844823418094428071622324930409841) (601670132064377546927897419268377492909676003811297194249552755149181909754397735204163195101489058104624980201532273863065751453457070556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (601670132064377546927897419268377492909676003811297194249552755149181909754397735204163195101489058104624980201532273863065751453457070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (601670132064377546927897419268377492909676003811297194249552755149181909754397735204163195101489058104624980201532273863065751453457070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61565689907353367626213033116840426953194627766681421821244591370240990513312164247661110114602817837844823418094428071622324930409841 : Int) * 601670132064377546927897419268377492909676003811297194249552755149181909754397735204163195101489058104624980201532273863065751453457070556640625 = (61565689907353367626213033116840426953194627766681421821244591370240990513312164247661110114602817837844823418094428071622324930409841 : Int) * 601670132064377546927897419268377492909676003811297194249552755149181909754397735204163195101489058104624980201532273863065751453457070556640625 := rfl
  have hBridge19 : (q11EdgeS001G038082F04LogP5 * (q11EdgeS001G038082F04LogY ^ 2)) = q11EdgeS001G038082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F04LogY ^ 2) 5 q11EdgeS001G038082F04LogP5 q11EdgeS001G038082F04LogP6 q11EdgeS001G038082F04LogP5_exact hBridge19
def q11EdgeS001G038082F04LogPositive : QI := ⟨((530873383145 : Rat) / 137438953472), ((2123493532615 : Rat) / 549755813888)⟩
theorem q11EdgeS001G038082F04LogPositive_exact : logPos q11EdgeS001G038082F04LogArgument q11EdgeS001G038082F04LogK = q11EdgeS001G038082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082F04LogArgument q11EdgeS001G038082F04LogK q11EdgeS001G038082F04LogDown q11EdgeS001G038082F04LogUp q11EdgeS001G038082F04LogY q11EdgeS001G038082F04LogH0 q11EdgeS001G038082F04LogP6 q11EdgeS001G038082F04LogPositive
    q11EdgeS001G038082F04LogDown_exact q11EdgeS001G038082F04LogUp_exact q11EdgeS001G038082F04LogY_exact q11EdgeS001G038082F04LogH0_exact q11EdgeS001G038082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F04LogDown = N3.frac (408790727267) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G038082F04LogUp = N3.frac (817581454535) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082F04LogY = N3.frac (-140965086621) (958546541155) := rfl
  have hBridge7 : q11EdgeS001G038082F04LogH0 = N3.frac (7255799904758458916235233081129282701992582533708003510238360921872986283294244327512923943442877350581818494892441360676) (7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875) := rfl
  have hBridge8 : q11EdgeS001G038082F04LogP6 = N3.frac (61565689907353367626213033116840426953194627766681421821244591370240990513312164247661110114602817837844823418094428071622324930409841) (601670132064377546927897419268377492909676003811297194249552755149181909754397735204163195101489058104624980201532273863065751453457070556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (408790727267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408790727266 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958546541155 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958546541154 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140965086621 : Int) * 1 < (0 : Int) * 958546541155 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140965086620 rfl
  have hBridge16 : q11EdgeS001G038082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G038082F04LogY) = N3.frac (140965086621) (958546541155) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140965086621) (958546541155))
  have hInt18 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140965086621 : Int) * (7255799904758458916235233081129282701992582533708003510238360921872986283294244327512923943442877350581818494892441360676 : Int) * (6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625 : Int) = (-1022814462078919711209569414493514056585981326163640367141722607708886924984517996858597217184410110690245028880212842485855443115796 : Int) * 958546541155 * 7203187658801906340030046796967563938048004632817239653906994230703929884245366974588284716823631771727549129207138671875 := rfl
  have hBridge22 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogH0) = N3.frac (-1022814462078919711209569414493514056585981326163640367141722607708886924984517996858597217184410110690245028880212842485855443115796) (6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1022814462078919711209569414493514056585981326163640367141722607708886924984517996858597217184410110690245028880212842485855443115796 : Int) * (6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625 : Int) = (-2045628924157839422419138828987028113171962652327280734283445215417773849969035993717194434368820221380490057760425684971710886231592 : Int) * 1 * 6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogH0)) = N3.frac (-2045628924157839422419138828987028113171962652327280734283445215417773849969035993717194434368820221380490057760425684971710886231592) (6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (601670132064377546927897419268377492909676003811297194249552755149181909754397735204163195101489058104624980201532273863065751453457070556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (576728824006581157395779767416354096497420470285021522861664949353948935622975304630116208420685775836267094880589115942543886160052188949346661610107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140965086621 : Int) * (61565689907353367626213033116840426953194627766681421821244591370240990513312164247661110114602817837844823418094428071622324930409841 : Int) * (576728824006581157395779767416354096497420470285021522861664949353948935622975304630116208420685775836267094880589115942543886160052188949346661610107421875 : Int) = (8678612810671692932285177363514552399291703815802098404743183400533770309353888486784527683958005453522479465088130351873695025812631033595837261 : Int) * 958546541155 * 601670132064377546927897419268377492909676003811297194249552755149181909754397735204163195101489058104624980201532273863065751453457070556640625 := rfl
  have hBridge32 : ((-q11EdgeS001G038082F04LogY) * q11EdgeS001G038082F04LogP6) = N3.frac (8678612810671692932285177363514552399291703815802098404743183400533770309353888486784527683958005453522479465088130351873695025812631033595837261) (576728824006581157395779767416354096497420470285021522861664949353948935622975304630116208420685775836267094880589115942543886160052188949346661610107421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958546541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140965086621 : Int) * (-140965086621 : Int) * (918811471560214108734025 : Int) = (19871155646066033197641 : Int) * 958546541155 * 958546541155 := rfl
  have hBridge37 : (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) = N3.frac (19871155646066033197641) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G038082F04LogY ^ 2) = (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogY) := pow_two q11EdgeS001G038082F04LogY
  have hBridge39 : (q11EdgeS001G038082F04LogY ^ 2) = N3.frac (19871155646066033197641) (918811471560214108734025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 918811471560214108734025 - (19871155646066033197641 : Int) * 1) * (918811471560214108734025 : Int) = (898940315914148075536384 : Int) * 1 * 918811471560214108734025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G038082F04LogY ^ 2)) = N3.frac (898940315914148075536384) (918811471560214108734025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (576728824006581157395779767416354096497420470285021522861664949353948935622975304630116208420685775836267094880589115942543886160052188949346661610107421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (918811471560214108734025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (564255897206976704933498624783716914927229197996661526299827576917727084568964356897379674024397291081006389947320645015848947789942395098680524800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (898940315914148075536384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8678612810671692932285177363514552399291703815802098404743183400533770309353888486784527683958005453522479465088130351873695025812631033595837261 : Int) * 918811471560214108734025 * (564255897206976704933498624783716914927229197996661526299827576917727084568964356897379674024397291081006389947320645015848947789942395098680524800000000000 : Int) = (8678612810671692932285177363514552399291703815802098404743183400533770309353888486784527683958005453522479465088130351873695025812631033595837261 : Int) * 576728824006581157395779767416354096497420470285021522861664949353948935622975304630116208420685775836267094880589115942543886160052188949346661610107421875 * (898940315914148075536384 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G038082F04LogY) * q11EdgeS001G038082F04LogP6) / ((1 : Rat) - (q11EdgeS001G038082F04LogY ^ 2))) = N3.frac (8678612810671692932285177363514552399291703815802098404743183400533770309353888486784527683958005453522479465088130351873695025812631033595837261) (564255897206976704933498624783716914927229197996661526299827576917727084568964356897379674024397291081006389947320645015848947789942395098680524800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (564255897206976704933498624783716914927229197996661526299827576917727084568964356897379674024397291081006389947320645015848947789942395098680524800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (282127948603488352466749312391858457463614598998330763149913788458863542284482178448689837012198645540503194973660322507924473894971197549340262400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8678612810671692932285177363514552399291703815802098404743183400533770309353888486784527683958005453522479465088130351873695025812631033595837261 : Int) * (282127948603488352466749312391858457463614598998330763149913788458863542284482178448689837012198645540503194973660322507924473894971197549340262400000000000 : Int) = (8678612810671692932285177363514552399291703815802098404743183400533770309353888486784527683958005453522479465088130351873695025812631033595837261 : Int) * 1 * 564255897206976704933498624783716914927229197996661526299827576917727084568964356897379674024397291081006389947320645015848947789942395098680524800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G038082F04LogY) * q11EdgeS001G038082F04LogP6) / ((1 : Rat) - (q11EdgeS001G038082F04LogY ^ 2)))) = N3.frac (8678612810671692932285177363514552399291703815802098404743183400533770309353888486784527683958005453522479465088130351873695025812631033595837261) (282127948603488352466749312391858457463614598998330763149913788458863542284482178448689837012198645540503194973660322507924473894971197549340262400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G038082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G038082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G038082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G038082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817581454535 : Int) * 549755813888 - (408790727267 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G038082F04LogUp - q11EdgeS001G038082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817581454534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (408790727267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (817581454534 : Int) = (1 : Int) * 1099511627776 * (408790727267 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G038082F04LogUp - q11EdgeS001G038082F04LogDown) / q11EdgeS001G038082F04LogDown) = N3.frac (1) (817581454534) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (282127948603488352466749312391858457463614598998330763149913788458863542284482178448689837012198645540503194973660322507924473894971197549340262400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (620681486927674375426848487262088606419952117796327678929810334609499793025860792587117641426837020189107028942052709517433842568936634608548577280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2045628924157839422419138828987028113171962652327280734283445215417773849969035993717194434368820221380490057760425684971710886231592 : Int) * 282127948603488352466749312391858457463614598998330763149913788458863542284482178448689837012198645540503194973660322507924473894971197549340262400000000000 - (8678612810671692932285177363514552399291703815802098404743183400533770309353888486784527683958005453522479465088130351873695025812631033595837261 : Int) * 6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625) * (620681486927674375426848487262088606419952117796327678929810334609499793025860792587117641426837020189107028942052709517433842568936634608548577280000000000 : Int) = (-183889831151649650622410849448765022939709321991014860037034567467296061352168066740543860446109047406619805223555390249778414813839187271237788572495466307 : Int) * 6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625 * 282127948603488352466749312391858457463614598998330763149913788458863542284482178448689837012198645540503194973660322507924473894971197549340262400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082F04LogY) * q11EdgeS001G038082F04LogP6) / ((1 : Rat) - (q11EdgeS001G038082F04LogY ^ 2))))) = N3.frac (-183889831151649650622410849448765022939709321991014860037034567467296061352168066740543860446109047406619805223555390249778414813839187271237788572495466307) (620681486927674375426848487262088606419952117796327678929810334609499793025860792587117641426837020189107028942052709517433842568936634608548577280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G038082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (620681486927674375426848487262088606419952117796327678929810334609499793025860792587117641426837020189107028942052709517433842568936634608548577280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30306713228890350362639086292094170235349224501773812447744645244604482081340859013042853585294776376421241647561167456905949344186359111745536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-183889831151649650622410849448765022939709321991014860037034567467296061352168066740543860446109047406619805223555390249778414813839187271237788572495466307 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 620681486927674375426848487262088606419952117796327678929810334609499793025860792587117641426837020189107028942052709517433842568936634608548577280000000000) * (30306713228890350362639086292094170235349224501773812447744645244604482081340859013042853585294776376421241647561167456905949344186359111745536000000000000000000000 : Int) = (117063081298163213699833921632850790705854513793712975461453171237174585476310077091122441678771737290871723319196132366882608868587470624655285788411688416159590697 : Int) * 620681486927674375426848487262088606419952117796327678929810334609499793025860792587117641426837020189107028942052709517433842568936634608548577280000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082F04LogY) * q11EdgeS001G038082F04LogP6) / ((1 : Rat) - (q11EdgeS001G038082F04LogY ^ 2))))) + ((q11EdgeS001G038082F04LogK : Rat) * L2.lo)) = N3.frac (117063081298163213699833921632850790705854513793712975461453171237174585476310077091122441678771737290871723319196132366882608868587470624655285788411688416159590697) (30306713228890350362639086292094170235349224501773812447744645244604482081340859013042853585294776376421241647561167456905949344186359111745536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (282127948603488352466749312391858457463614598998330763149913788458863542284482178448689837012198645540503194973660322507924473894971197549340262400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3103407434638371877134242436310443032099760588981638394649051673047498965129303962935588207134185100945535144710263547587169212844683173042742886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2045628924157839422419138828987028113171962652327280734283445215417773849969035993717194434368820221380490057760425684971710886231592 : Int) * 282127948603488352466749312391858457463614598998330763149913788458863542284482178448689837012198645540503194973660322507924473894971197549340262400000000000 + (8678612810671692932285177363514552399291703815802098404743183400533770309353888486784527683958005453522479465088130351873695025812631033595837261 : Int) * 6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625) * (3103407434638371877134242436310443032099760588981638394649051673047498965129303962935588207134185100945535144710263547587169212844683173042742886400000000000 : Int) = (-919449155567318771277277002733551212701226457170656816237526672432130271949097386896933755521285627986022906140282403016953206327974645788311060123368911793 : Int) * 6904590615634949613556066676006044955542225543136380873507258601903792091409036040825267095495640872954806736826834961460221728515625 * 282127948603488352466749312391858457463614598998330763149913788458863542284482178448689837012198645540503194973660322507924473894971197549340262400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F04LogY) * q11EdgeS001G038082F04LogP6) / ((1 : Rat) - (q11EdgeS001G038082F04LogY ^ 2))))) = N3.frac (-919449155567318771277277002733551212701226457170656816237526672432130271949097386896933755521285627986022906140282403016953206327974645788311060123368911793) (3103407434638371877134242436310443032099760588981638394649051673047498965129303962935588207134185100945535144710263547587169212844683173042742886400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3103407434638371877134242436310443032099760588981638394649051673047498965129303962935588207134185100945535144710263547587169212844683173042742886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817581454534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3103407434638371877134242436310443032099760588981638394649051673047498965129303962935588207134185100945535144710263547587169212844683173042742886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-919449155567318771277277002733551212701226457170656816237526672432130271949097386896933755521285627986022906140282403016953206327974645788311060123368911793 : Int) * 817581454534 + (1 : Int) * 3103407434638371877134242436310443032099760588981638394649051673047498965129303962935588207134185100945535144710263547587169212844683173042742886400000000000) * (3103407434638371877134242436310443032099760588981638394649051673047498965129303962935588207134185100945535144710263547587169212844683173042742886400000000000 : Int) = (-919449155563522932443815164030852826187838759124914783257708868512832532619332078689447643219944208078743714273414974431907224251218028479014010523368911793 : Int) * 3103407434638371877134242436310443032099760588981638394649051673047498965129303962935588207134185100945535144710263547587169212844683173042742886400000000000 * 817581454534 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F04LogY) * q11EdgeS001G038082F04LogP6) / ((1 : Rat) - (q11EdgeS001G038082F04LogY ^ 2))))) + ((q11EdgeS001G038082F04LogUp - q11EdgeS001G038082F04LogDown) / q11EdgeS001G038082F04LogDown)) = N3.frac (-919449155563522932443815164030852826187838759124914783257708868512832532619332078689447643219944208078743714273414974431907224251218028479014010523368911793) (3103407434638371877134242436310443032099760588981638394649051673047498965129303962935588207134185100945535144710263547587169212844683173042742886400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G038082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3103407434638371877134242436310443032099760588981638394649051673047498965129303962935588207134185100945535144710263547587169212844683173042742886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (30306713228890350362639086292094170235349224501773812447744645244604482081340859013042853585294776376421241647561167456905949344186359111745536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-919449155563522932443815164030852826187838759124914783257708868512832532619332078689447643219944208078743714273414974431907224251218028479014010523368911793 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 3103407434638371877134242436310443032099760588981638394649051673047498965129303962935588207134185100945535144710263547587169212844683173042742886400000000000) * (30306713228890350362639086292094170235349224501773812447744645244604482081340859013042853585294776376421241647561167456905949344186359111745536000000000000000000000 : Int) = (117063081300064828159666534209225815313017729667228817015360031904728663645347211515454049616285183118332356532937998454994503992476528136009757933100912232373032663 : Int) * 3103407434638371877134242436310443032099760588981638394649051673047498965129303962935588207134185100945535144710263547587169212844683173042742886400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F04LogY) * q11EdgeS001G038082F04LogP6) / ((1 : Rat) - (q11EdgeS001G038082F04LogY ^ 2))))) + ((q11EdgeS001G038082F04LogUp - q11EdgeS001G038082F04LogDown) / q11EdgeS001G038082F04LogDown)) + ((q11EdgeS001G038082F04LogK : Rat) * L2.hi)) = N3.frac (117063081300064828159666534209225815313017729667228817015360031904728663645347211515454049616285183118332356532937998454994503992476528136009757933100912232373032663) (30306713228890350362639086292094170235349224501773812447744645244604482081340859013042853585294776376421241647561167456905949344186359111745536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30306713228890350362639086292094170235349224501773812447744645244604482081340859013042853585294776376421241647561167456905949344186359111745536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246987065160 : Int) * 30306713228890350362639086292094170235349224501773812447744645244604482081340859013042853585294776376421241647561167456905949344186359111745536000000000000000000000 ≤ (117063081298163213699833921632850790705854513793712975461453171237174585476310077091122441678771737290871723319196132366882608868587470624655285788411688416159590697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6881883959023831432386166151559019892071782963414280894952560540117931175880019627292916654060404040671477126358332396491508255318374727889288076154869852376399872 rfl
  have hInt115 : (117063081298163213699833921632850790705854513793712975461453171237174585476310077091122441678771737290871723319196132366882608868587470624655285788411688416159590697 : Int) * 1099511627776 < ((4246987065160 : Int)+1) * 30306713228890350362639086292094170235349224501773812447744645244604482081340859013042853585294776376421241647561167456905949344186359111745536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23424829269866518930252920140535150343277441538359531552792084704486550905460839385749936931234372335749764521202835060414441088867984383856247923845130147623600127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082F04LogY) * q11EdgeS001G038082F04LogP6) / ((1 : Rat) - (q11EdgeS001G038082F04LogY ^ 2))))) + ((q11EdgeS001G038082F04LogK : Rat) * L2.lo))) = N3.frac (4246987065160) 1099511627776 := root129_rdn_cert (4246987065160 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30306713228890350362639086292094170235349224501773812447744645244604482081340859013042853585294776376421241647561167456905949344186359111745536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246987065230 : Int)-1) * 30306713228890350362639086292094170235349224501773812447744645244604482081340859013042853585294776376421241647561167456905949344186359111745536000000000000000000000 < (117063081300064828159666534209225815313017729667228817015360031904728663645347211515454049616285183118332356532937998454994503992476528136009757933100912232373032663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6565881298524478751161639251143708453259967399654846876986514807574021050731691910186934906756899468615117864361027965435811450294866361945575886983106540746047487 rfl
  have hInt119 : (117063081300064828159666534209225815313017729667228817015360031904728663645347211515454049616285183118332356532937998454994503992476528136009757933100912232373032663 : Int) * 1099511627776 ≤ (4246987065230 : Int) * 30306713228890350362639086292094170235349224501773812447744645244604482081340859013042853585294776376421241647561167456905949344186359111745536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23740831930365871611477447040950461782089257102118965570758130437030461030609167102855918678537876907806123783200139491470137893891492749799960113016893459253952512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F04LogY) * q11EdgeS001G038082F04LogP6) / ((1 : Rat) - (q11EdgeS001G038082F04LogY ^ 2))))) + ((q11EdgeS001G038082F04LogUp - q11EdgeS001G038082F04LogDown) / q11EdgeS001G038082F04LogDown)) + ((q11EdgeS001G038082F04LogK : Rat) * L2.hi))) = N3.frac (4246987065230) 1099511627776 := root129_rup_cert (4246987065230 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G038082F04LogPositive.lo = N3.frac (530873383145) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G038082F04LogPositive.hi = N3.frac (2123493532615) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246987065160 : Int) * 137438953472 = (530873383145 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082F04LogY) * q11EdgeS001G038082F04LogP6) / ((1 : Rat) - (q11EdgeS001G038082F04LogY ^ 2))))) + ((q11EdgeS001G038082F04LogK : Rat) * L2.lo))) = q11EdgeS001G038082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246987065230 : Int) * 549755813888 = (2123493532615 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G038082F04LogY * q11EdgeS001G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082F04LogY) * q11EdgeS001G038082F04LogP6) / ((1 : Rat) - (q11EdgeS001G038082F04LogY ^ 2))))) + ((q11EdgeS001G038082F04LogUp - q11EdgeS001G038082F04LogDown) / q11EdgeS001G038082F04LogDown)) + ((q11EdgeS001G038082F04LogK : Rat) * L2.hi))) = q11EdgeS001G038082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G038082F04LogValue : QI := ⟨((530873383145 : Rat) / 137438953472), ((2123493532615 : Rat) / 549755813888)⟩
theorem q11EdgeS001G038082F04LogValue_exact : logI q11EdgeS001G038082F04LogArgument = q11EdgeS001G038082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082F04LogArgument q11EdgeS001G038082F04LogK q11EdgeS001G038082F04LogPositive q11EdgeS001G038082F04LogValue q11EdgeS001G038082F04LogK_exact q11EdgeS001G038082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F04LogArgument = N3.frac (74900001296996555425116172970170318205905481) (1573876482921484851173882678244162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt7 : (0 : Int) * 1573876482921484851173882678244162025000000 < (74900001296996555425116172970170318205905481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74900001296996555425116172970170318205905480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082F04LogPositive.lo = N3.frac (530873383145) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G038082F04LogPositive.hi = N3.frac (2123493532615) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G038082F04LogValue.lo = N3.frac (530873383145) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G038082F04LogValue.hi = N3.frac (2123493532615) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (530873383145 : Int) * 137438953472 = (530873383145 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G038082F04LogPositive.lo = q11EdgeS001G038082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2123493532615 : Int) * 549755813888 = (2123493532615 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G038082F04LogPositive.hi = q11EdgeS001G038082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082F04AtanMagnitude : Rat := ((8652758270651289110941 : Rat) / 172556097175000000000)
def q11EdgeS001G038082F04AtanReduced : Rat := ((172556097175000000000 : Rat) / 8652758270651289110941)
def q11EdgeS001G038082F04AtanRatio : Rat := ((172556097175000000000 : Rat) / 8652758270651289110941)
def q11EdgeS001G038082F04AtanDown : Rat := ((21926815629 : Rat) / 1099511627776)
def q11EdgeS001G038082F04AtanUp : Rat := ((10963407815 : Rat) / 549755813888)
def q11EdgeS001G038082F04AtanIndex : Nat := 0
theorem q11EdgeS001G038082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082F04AtanArgument = q11EdgeS001G038082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082F04AtanArgument = N3.frac (8652758270651289110941) (172556097175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (0 : Int) * 172556097175000000000 ≤ (8652758270651289110941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8652758270651289110941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082F04AtanMagnitude = N3.frac (8652758270651289110941) (172556097175000000000) := rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8652758270651289110941 : Int) * 172556097175000000000 = (8652758270651289110941 : Int) * 172556097175000000000 := rfl
  have hBridge11 : q11EdgeS001G038082F04AtanArgument = q11EdgeS001G038082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082F04AtanMagnitude = q11EdgeS001G038082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G038082F04AtanMagnitude = N3.frac (8652758270651289110941) (172556097175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (1 : Int) * 172556097175000000000 < (8652758270651289110941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8480202173476289110940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8652758270651289110941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8652758270651289110941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 172556097175000000000 * (8652758270651289110941 : Int) = (172556097175000000000 : Int) * 1 * (8652758270651289110941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082F04AtanMagnitude) = N3.frac (172556097175000000000) (8652758270651289110941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082F04AtanReduced = N3.frac (172556097175000000000) (8652758270651289110941) := rfl
  have hInt14 : (8652758270651289110941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8652758270651289110941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (172556097175000000000 : Int) * 8652758270651289110941 = (172556097175000000000 : Int) * 8652758270651289110941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082F04AtanMagnitude) = q11EdgeS001G038082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082F04AtanIndex_exact : atIdx q11EdgeS001G038082F04AtanReduced = q11EdgeS001G038082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G038082F04AtanReduced = N3.frac (172556097175000000000) (8652758270651289110941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8652758270651289110941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8652758270651289110940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (172556097175000000000 : Int) * 8 < (1 : Int) * 8652758270651289110941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7272309493251289110940 rfl
  have hBridge13 : q11EdgeS001G038082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082F04AtanIndex]
theorem q11EdgeS001G038082F04AtanRatio_exact : (q11EdgeS001G038082F04AtanReduced - (q11EdgeS001G038082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082F04AtanReduced * ((q11EdgeS001G038082F04AtanIndex : Rat) / 4)) = q11EdgeS001G038082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G038082F04AtanReduced = N3.frac (172556097175000000000) (8652758270651289110941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8652758270651289110941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8652758270651289110941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((172556097175000000000 : Int) * 1 - (0 : Int) * 8652758270651289110941) * (8652758270651289110941 : Int) = (172556097175000000000 : Int) * 8652758270651289110941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082F04AtanReduced - ((q11EdgeS001G038082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (172556097175000000000) (8652758270651289110941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8652758270651289110941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172556097175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8652758270651289110941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082F04AtanReduced * ((q11EdgeS001G038082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082F04AtanReduced * ((q11EdgeS001G038082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8652758270651289110941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8652758270651289110941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (172556097175000000000 : Int) * 1 * (8652758270651289110941 : Int) = (172556097175000000000 : Int) * 8652758270651289110941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082F04AtanReduced - ((q11EdgeS001G038082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082F04AtanReduced * ((q11EdgeS001G038082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (172556097175000000000) (8652758270651289110941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082F04AtanRatio = N3.frac (172556097175000000000) (8652758270651289110941) := rfl
  have hInt35 : (8652758270651289110941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8652758270651289110941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (172556097175000000000 : Int) * 8652758270651289110941 = (172556097175000000000 : Int) * 8652758270651289110941 := rfl
  have hBridge38 : ((q11EdgeS001G038082F04AtanReduced - ((q11EdgeS001G038082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082F04AtanReduced * ((q11EdgeS001G038082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082F04AtanDown_exact : rdn q11EdgeS001G038082F04AtanRatio = q11EdgeS001G038082F04AtanDown := by
  have hBridge1 : q11EdgeS001G038082F04AtanRatio = N3.frac (172556097175000000000) (8652758270651289110941) := rfl
  have hInt2 : 0 < (8652758270651289110941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21926815629 : Int) * 8652758270651289110941 ≤ (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4682187046021366303111 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 < ((21926815629 : Int)+1) * 8652758270651289110941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3970571224629922807829 rfl
  have hBridge5 : (rdn q11EdgeS001G038082F04AtanRatio) = N3.frac (21926815629) 1099511627776 := root129_rdn_cert (21926815629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21926815629 : Int) * 1099511627776 = (21926815629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082F04AtanRatio) = q11EdgeS001G038082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082F04AtanUp_exact : rup q11EdgeS001G038082F04AtanRatio = q11EdgeS001G038082F04AtanUp := by
  have hBridge1 : q11EdgeS001G038082F04AtanRatio = N3.frac (172556097175000000000) (8652758270651289110941) := rfl
  have hInt2 : 0 < (8652758270651289110941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21926815630 : Int)-1) * 8652758270651289110941 < (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4682187046021366303110 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 ≤ (21926815630 : Int) * 8652758270651289110941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3970571224629922807830 rfl
  have hBridge5 : (rup q11EdgeS001G038082F04AtanRatio) = N3.frac (21926815630) 1099511627776 := root129_rup_cert (21926815630 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082F04AtanUp = N3.frac (10963407815) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21926815630 : Int) * 549755813888 = (10963407815 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082F04AtanRatio) = q11EdgeS001G038082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082F04AtanH0 : Rat := ((994034442451360849135989536865616125357225371082658964343321476424895013534106060403245956279008269136336059412220822022277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G038082F04AtanH1 : Rat := ((822158836061504173938801472160802737422498662783473647049840705541885971151992079817436154289924489 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G038082F04AtanH2 : Rat := ((136008589175093061668742101890541046337826514443956717364358231561308375477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G038082F04AtanH3 : Rat := ((16071546851555217990127440110358265481720147691255 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G038082F04AtanH4 : Rat := ((13293856948568267493777167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G038082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082F04AtanP1 : Rat := ((480785243628158665641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G038082F04AtanP2 : Rat := ((231154450490587882800111180745881633940881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G038082F04AtanP3 : Rat := ((111135648794850435622053256751286756647281497501515625239969721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G038082F04AtanP4 : Rat := ((53432379981605644691324790598625341410871763730981115109956106149478403362603056161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G038082F04AtanP5 : Rat := ((25689499827088617924358531333860336027160179836779609492368535173651019116877635813308935361442344064201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G038082F04AtanP6 : Rat := ((12351132433052341083665558567697085898432058223026602588074585502341128850600057926424877056585244846942428274366716996817841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G038082F04AtanH6_exact : hsum (-q11EdgeS001G038082F04AtanDown ^ 2) 6 0 = q11EdgeS001G038082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge8 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (-480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082F04AtanH5_exact : hsum (-q11EdgeS001G038082F04AtanDown ^ 2) 5 1 = q11EdgeS001G038082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge8 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (-480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-480785243628158665641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH6)) = q11EdgeS001G038082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F04AtanDown ^ 2) 5 0 q11EdgeS001G038082F04AtanH6 q11EdgeS001G038082F04AtanH5 q11EdgeS001G038082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ab357b67b2e4fbe1 : q11EdgeS001G038082F04AtanH4 = N3.frac (13293856948568267493777167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanH4_exact : hsum (-q11EdgeS001G038082F04AtanDown ^ 2) 4 2 = q11EdgeS001G038082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge8 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (-480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F04AtanH4 = N3.frac (13293856948568267493777167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab357b67b2e4fbe1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-480785243628158665641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-480785243628158665641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH5) = N3.frac (-480785243628158665641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-480785243628158665641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293856948568267493777167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH5)) = N3.frac (13293856948568267493777167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293856948568267493777167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293856948568267493777167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH5)) = q11EdgeS001G038082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F04AtanDown ^ 2) 4 1 q11EdgeS001G038082F04AtanH5 q11EdgeS001G038082F04AtanH4 q11EdgeS001G038082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_015129c44f6c3b51 : q11EdgeS001G038082F04AtanH3 = N3.frac (16071546851555217990127440110358265481720147691255) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanH3_exact : hsum (-q11EdgeS001G038082F04AtanDown ^ 2) 3 3 = q11EdgeS001G038082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge8 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (-480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F04AtanH3 = N3.frac (16071546851555217990127440110358265481720147691255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_015129c44f6c3b51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F04AtanH4 = N3.frac (13293856948568267493777167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab357b67b2e4fbe1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-480785243628158665641 : Int) * (13293856948568267493777167 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-710165583530587159013292788692533499301468783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH4) = N3.frac (-710165583530587159013292788692533499301468783) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-710165583530587159013292788692533499301468783 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16071546851555217990127440110358265481720147691255 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH4)) = N3.frac (16071546851555217990127440110358265481720147691255) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16071546851555217990127440110358265481720147691255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16071546851555217990127440110358265481720147691255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH4)) = q11EdgeS001G038082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F04AtanDown ^ 2) 3 2 q11EdgeS001G038082F04AtanH4 q11EdgeS001G038082F04AtanH3 q11EdgeS001G038082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8bbf29201821f173 : q11EdgeS001G038082F04AtanH2 = N3.frac (136008589175093061668742101890541046337826514443956717364358231561308375477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanH2_exact : hsum (-q11EdgeS001G038082F04AtanDown ^ 2) 2 4 = q11EdgeS001G038082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge8 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (-480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F04AtanH2 = N3.frac (136008589175093061668742101890541046337826514443956717364358231561308375477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8bbf29201821f173
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F04AtanH3 = N3.frac (16071546851555217990127440110358265481720147691255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_015129c44f6c3b51
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-480785243628158665641 : Int) * (16071546851555217990127440110358265481720147691255 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-7726962568506341834361133332735876177949123093188482201089187644669455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH3) = N3.frac (-7726962568506341834361133332735876177949123093188482201089187644669455) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-7726962568506341834361133332735876177949123093188482201089187644669455 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136008589175093061668742101890541046337826514443956717364358231561308375477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH3)) = N3.frac (136008589175093061668742101890541046337826514443956717364358231561308375477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136008589175093061668742101890541046337826514443956717364358231561308375477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136008589175093061668742101890541046337826514443956717364358231561308375477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH3)) = q11EdgeS001G038082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F04AtanDown ^ 2) 2 3 q11EdgeS001G038082F04AtanH3 q11EdgeS001G038082F04AtanH2 q11EdgeS001G038082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_42d9b5a5fa7df532 : q11EdgeS001G038082F04AtanH1 = N3.frac (822158836061504173938801472160802737422498662783473647049840705541885971151992079817436154289924489) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanH1_exact : hsum (-q11EdgeS001G038082F04AtanDown ^ 2) 1 5 = q11EdgeS001G038082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge8 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (-480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F04AtanH1 = N3.frac (822158836061504173938801472160802737422498662783473647049840705541885971151992079817436154289924489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42d9b5a5fa7df532
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F04AtanH2 = N3.frac (136008589175093061668742101890541046337826514443956717364358231561308375477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8bbf29201821f173
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-480785243628158665641 : Int) * (136008589175093061668742101890541046337826514443956717364358231561308375477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-65390922682069261093961571491608899847526107945889793256771156556207757851510647134749726885757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH2) = N3.frac (-65390922682069261093961571491608899847526107945889793256771156556207757851510647134749726885757) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-65390922682069261093961571491608899847526107945889793256771156556207757851510647134749726885757 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822158836061504173938801472160802737422498662783473647049840705541885971151992079817436154289924489 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH2)) = N3.frac (822158836061504173938801472160802737422498662783473647049840705541885971151992079817436154289924489) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822158836061504173938801472160802737422498662783473647049840705541885971151992079817436154289924489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822158836061504173938801472160802737422498662783473647049840705541885971151992079817436154289924489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH2)) = q11EdgeS001G038082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F04AtanDown ^ 2) 1 4 q11EdgeS001G038082F04AtanH2 q11EdgeS001G038082F04AtanH1 q11EdgeS001G038082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3d94ca85ec6bdd23 : q11EdgeS001G038082F04AtanH0 = N3.frac (994034442451360849135989536865616125357225371082658964343321476424895013534106060403245956279008269136336059412220822022277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanH0_exact : hsum (-q11EdgeS001G038082F04AtanDown ^ 2) 0 6 = q11EdgeS001G038082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge8 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (-480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F04AtanH0 = N3.frac (994034442451360849135989536865616125357225371082658964343321476424895013534106060403245956279008269136336059412220822022277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d94ca85ec6bdd23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F04AtanH1 = N3.frac (822158836061504173938801472160802737422498662783473647049840705541885971151992079817436154289924489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42d9b5a5fa7df532
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-480785243628158665641 : Int) * (822158836061504173938801472160802737422498662783473647049840705541885971151992079817436154289924489 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-131760612098957881539344355543446259711359156592088096482375843254320942377799529167504733844795966486661797286962927483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH1) = N3.frac (-131760612098957881539344355543446259711359156592088096482375843254320942377799529167504733844795966486661797286962927483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-131760612098957881539344355543446259711359156592088096482375843254320942377799529167504733844795966486661797286962927483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994034442451360849135989536865616125357225371082658964343321476424895013534106060403245956279008269136336059412220822022277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH1)) = N3.frac (994034442451360849135989536865616125357225371082658964343321476424895013534106060403245956279008269136336059412220822022277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994034442451360849135989536865616125357225371082658964343321476424895013534106060403245956279008269136336059412220822022277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994034442451360849135989536865616125357225371082658964343321476424895013534106060403245956279008269136336059412220822022277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082F04AtanDown ^ 2)) * q11EdgeS001G038082F04AtanH1)) = q11EdgeS001G038082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F04AtanDown ^ 2) 0 5 q11EdgeS001G038082F04AtanH1 q11EdgeS001G038082F04AtanH0 q11EdgeS001G038082F04AtanH1_exact hBridge33
theorem q11EdgeS001G038082F04AtanP0_exact : (q11EdgeS001G038082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G038082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca5077bf1c2409de : q11EdgeS001G038082F04AtanP1 = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanP1_exact : (q11EdgeS001G038082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G038082F04AtanP1 = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ca5077bf1c2409de
  have hBridge2 : q11EdgeS001G038082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge10 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (480785243628158665641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F04AtanP0 * (q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (480785243628158665641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (480785243628158665641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F04AtanP0 * (q11EdgeS001G038082F04AtanDown ^ 2)) = q11EdgeS001G038082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F04AtanDown ^ 2) 0 q11EdgeS001G038082F04AtanP0 q11EdgeS001G038082F04AtanP1 q11EdgeS001G038082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b66baa149e31d6bd : q11EdgeS001G038082F04AtanP2 = N3.frac (231154450490587882800111180745881633940881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanP2_exact : (q11EdgeS001G038082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G038082F04AtanP2 = N3.frac (231154450490587882800111180745881633940881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b66baa149e31d6bd
  have hBridge2 : q11EdgeS001G038082F04AtanP1 = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ca5077bf1c2409de
  have hBridge3 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge10 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (480785243628158665641 : Int) * (480785243628158665641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (231154450490587882800111180745881633940881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F04AtanP1 * (q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (231154450490587882800111180745881633940881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231154450490587882800111180745881633940881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (231154450490587882800111180745881633940881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F04AtanP1 * (q11EdgeS001G038082F04AtanDown ^ 2)) = q11EdgeS001G038082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F04AtanDown ^ 2) 1 q11EdgeS001G038082F04AtanP1 q11EdgeS001G038082F04AtanP2 q11EdgeS001G038082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c641a190daaa08b4 : q11EdgeS001G038082F04AtanP3 = N3.frac (111135648794850435622053256751286756647281497501515625239969721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanP3_exact : (q11EdgeS001G038082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G038082F04AtanP3 = N3.frac (111135648794850435622053256751286756647281497501515625239969721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c641a190daaa08b4
  have hBridge2 : q11EdgeS001G038082F04AtanP2 = N3.frac (231154450490587882800111180745881633940881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b66baa149e31d6bd
  have hBridge3 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge10 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (231154450490587882800111180745881633940881 : Int) * (480785243628158665641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (111135648794850435622053256751286756647281497501515625239969721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F04AtanP2 * (q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (111135648794850435622053256751286756647281497501515625239969721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111135648794850435622053256751286756647281497501515625239969721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (111135648794850435622053256751286756647281497501515625239969721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F04AtanP2 * (q11EdgeS001G038082F04AtanDown ^ 2)) = q11EdgeS001G038082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F04AtanDown ^ 2) 2 q11EdgeS001G038082F04AtanP2 q11EdgeS001G038082F04AtanP3 q11EdgeS001G038082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_94770de6d9d1f5fd : q11EdgeS001G038082F04AtanP4 = N3.frac (53432379981605644691324790598625341410871763730981115109956106149478403362603056161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanP4_exact : (q11EdgeS001G038082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G038082F04AtanP4 = N3.frac (53432379981605644691324790598625341410871763730981115109956106149478403362603056161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_94770de6d9d1f5fd
  have hBridge2 : q11EdgeS001G038082F04AtanP3 = N3.frac (111135648794850435622053256751286756647281497501515625239969721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c641a190daaa08b4
  have hBridge3 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge10 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111135648794850435622053256751286756647281497501515625239969721 : Int) * (480785243628158665641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (53432379981605644691324790598625341410871763730981115109956106149478403362603056161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F04AtanP3 * (q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (53432379981605644691324790598625341410871763730981115109956106149478403362603056161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53432379981605644691324790598625341410871763730981115109956106149478403362603056161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (53432379981605644691324790598625341410871763730981115109956106149478403362603056161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F04AtanP3 * (q11EdgeS001G038082F04AtanDown ^ 2)) = q11EdgeS001G038082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F04AtanDown ^ 2) 3 q11EdgeS001G038082F04AtanP3 q11EdgeS001G038082F04AtanP4 q11EdgeS001G038082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_596a05607ce839fd : q11EdgeS001G038082F04AtanP5 = N3.frac (25689499827088617924358531333860336027160179836779609492368535173651019116877635813308935361442344064201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanP5_exact : (q11EdgeS001G038082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G038082F04AtanP5 = N3.frac (25689499827088617924358531333860336027160179836779609492368535173651019116877635813308935361442344064201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_596a05607ce839fd
  have hBridge2 : q11EdgeS001G038082F04AtanP4 = N3.frac (53432379981605644691324790598625341410871763730981115109956106149478403362603056161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_94770de6d9d1f5fd
  have hBridge3 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge10 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53432379981605644691324790598625341410871763730981115109956106149478403362603056161 : Int) * (480785243628158665641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (25689499827088617924358531333860336027160179836779609492368535173651019116877635813308935361442344064201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F04AtanP4 * (q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (25689499827088617924358531333860336027160179836779609492368535173651019116877635813308935361442344064201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25689499827088617924358531333860336027160179836779609492368535173651019116877635813308935361442344064201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (25689499827088617924358531333860336027160179836779609492368535173651019116877635813308935361442344064201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F04AtanP4 * (q11EdgeS001G038082F04AtanDown ^ 2)) = q11EdgeS001G038082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F04AtanDown ^ 2) 4 q11EdgeS001G038082F04AtanP4 q11EdgeS001G038082F04AtanP5 q11EdgeS001G038082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e225a09a09c555e : q11EdgeS001G038082F04AtanP6 = N3.frac (12351132433052341083665558567697085898432058223026602588074585502341128850600057926424877056585244846942428274366716996817841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanP6_exact : (q11EdgeS001G038082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G038082F04AtanP6 = N3.frac (12351132433052341083665558567697085898432058223026602588074585502341128850600057926424877056585244846942428274366716996817841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1e225a09a09c555e
  have hBridge2 : q11EdgeS001G038082F04AtanP5 = N3.frac (25689499827088617924358531333860336027160179836779609492368535173651019116877635813308935361442344064201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_596a05607ce839fd
  have hBridge3 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21926815629 : Int) * (21926815629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (480785243628158665641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F04AtanDown ^ 2) = (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanDown) := pow_two q11EdgeS001G038082F04AtanDown
  have hBridge10 : (q11EdgeS001G038082F04AtanDown ^ 2) = N3.frac (480785243628158665641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25689499827088617924358531333860336027160179836779609492368535173651019116877635813308935361442344064201 : Int) * (480785243628158665641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12351132433052341083665558567697085898432058223026602588074585502341128850600057926424877056585244846942428274366716996817841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F04AtanP5 * (q11EdgeS001G038082F04AtanDown ^ 2)) = N3.frac (12351132433052341083665558567697085898432058223026602588074585502341128850600057926424877056585244846942428274366716996817841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12351132433052341083665558567697085898432058223026602588074585502341128850600057926424877056585244846942428274366716996817841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12351132433052341083665558567697085898432058223026602588074585502341128850600057926424877056585244846942428274366716996817841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F04AtanP5 * (q11EdgeS001G038082F04AtanDown ^ 2)) = q11EdgeS001G038082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F04AtanDown ^ 2) 5 q11EdgeS001G038082F04AtanP5 q11EdgeS001G038082F04AtanP6 q11EdgeS001G038082F04AtanP5_exact hBridge19
def q11EdgeS001G038082F04AtanSeries : QI := ⟨((342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339 : Rat) / (5005 * 2 ^ 520)), ((342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G038082F04AtanShifted : QI := ⟨((342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339 : Rat) / (5005 * 2 ^ 520)), ((342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G038082F04AtanPositive : QI := ⟨((508163614266916994167622136387634935952699107058506683695905608545419292741273285950353633367799093964763422705883443506252549314507475809335071346027758734871011165895562423 : Rat) / (95462799072265625 * 2 ^ 520)), ((508163614267215005023877397885385679854193802070003423783980977834530228881896429206580517586524238357125383542879754909427106457427451280637356076650415772951509528036076361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G038082F04AtanValue : QI := ⟨((106574057287 : Rat) / 68719476736), ((852592458297 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_65c41905cda84cea : q11EdgeS001G038082F04AtanSeries.lo = N3.frac (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89f355febc73e5ae : q11EdgeS001G038082F04AtanSeries.hi = N3.frac (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanSeries_exact : atser q11EdgeS001G038082F04AtanRatio = q11EdgeS001G038082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082F04AtanRatio q11EdgeS001G038082F04AtanDown q11EdgeS001G038082F04AtanUp q11EdgeS001G038082F04AtanH0 q11EdgeS001G038082F04AtanP6 q11EdgeS001G038082F04AtanSeries
    q11EdgeS001G038082F04AtanDown_exact q11EdgeS001G038082F04AtanUp_exact q11EdgeS001G038082F04AtanH0_exact q11EdgeS001G038082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F04AtanDown = N3.frac (21926815629) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082F04AtanUp = N3.frac (10963407815) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082F04AtanH0 = N3.frac (994034442451360849135989536865616125357225371082658964343321476424895013534106060403245956279008269136336059412220822022277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d94ca85ec6bdd23
  have hBridge7 : q11EdgeS001G038082F04AtanP6 = N3.frac (12351132433052341083665558567697085898432058223026602588074585502341128850600057926424877056585244846942428274366716996817841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1e225a09a09c555e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21926815629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21926815629 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (21926815629 : Int) * (994034442451360849135989536865616125357225371082658964343321476424895013534106060403245956279008269136336059412220822022277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (21796009948506800139153726523325463330197232474730571230240095071044743027443803289793511476469609200318851839316156073917290709767233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanH0) = N3.frac (21796009948506800139153726523325463330197232474730571230240095071044743027443803289793511476469609200318851839316156073917290709767233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21926815629 : Int) * (12351132433052341083665558567697085898432058223026602588074585502341128850600057926424877056585244846942428274366716996817841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (270821003668900868648356766211195317615495560839297677310965670410430280170840156169438326338736864080728949149595630323245379304836989 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanP6) = N3.frac (270821003668900868648356766211195317615495560839297677310965670410430280170840156169438326338736864080728949149595630323245379304836989) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (270821003668900868648356766211195317615495560839297677310965670410430280170840156169438326338736864080728949149595630323245379304836989 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (270821003668900868648356766211195317615495560839297677310965670410430280170840156169438326338736864080728949149595630323245379304836989 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanP6) / (13 : Rat)) = N3.frac (270821003668900868648356766211195317615495560839297677310965670410430280170840156169438326338736864080728949149595630323245379304836989) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((21796009948506800139153726523325463330197232474730571230240095071044743027443803289793511476469609200318851839316156073917290709767233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (270821003668900868648356766211195317615495560839297677310965670410430280170840156169438326338736864080728949149595630323245379304836989 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanH0) - ((q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanP6) / (13 : Rat))) = N3.frac (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((21796009948506800139153726523325463330197232474730571230240095071044743027443803289793511476469609200318851839316156073917290709767233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (270821003668900868648356766211195317615495560839297677310965670410430280170840156169438326338736864080728949149595630323245379304836989 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (342546869487253532293947163455887300647166416603452850766442784498388909772714737886330489085807263041593841319372968113902046607407670362146623330142020143869 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanH0) + ((q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanP6) / (13 : Rat))) = N3.frac (342546869487253532293947163455887300647166416603452850766442784498388909772714737886330489085807263041593841319372968113902046607407670362146623330142020143869) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10963407815 : Int) * 1099511627776 - (21926815629 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G038082F04AtanUp - q11EdgeS001G038082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((342546869487253532293947163455887300647166416603452850766442784498388909772714737886330489085807263041593841319372968113902046607407670362146623330142020143869 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanH0) + ((q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G038082F04AtanUp - q11EdgeS001G038082F04AtanDown)) = N3.frac (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082F04AtanSeries.lo = N3.frac (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65c41905cda84cea
  have hBridge52 : q11EdgeS001G038082F04AtanSeries.hi = N3.frac (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89f355febc73e5ae
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanH0) - ((q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanP6) / (13 : Rat))) = q11EdgeS001G038082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanH0) + ((q11EdgeS001G038082F04AtanDown * q11EdgeS001G038082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G038082F04AtanUp - q11EdgeS001G038082F04AtanDown)) = q11EdgeS001G038082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_04f5f14802a5809c : q11EdgeS001G038082F04AtanShifted.lo = N3.frac (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d227be49f0f63fff : q11EdgeS001G038082F04AtanShifted.hi = N3.frac (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanShifted_exact : atanS q11EdgeS001G038082F04AtanReduced = q11EdgeS001G038082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082F04AtanReduced q11EdgeS001G038082F04AtanRatio q11EdgeS001G038082F04AtanIndex q11EdgeS001G038082F04AtanSeries q11EdgeS001G038082F04AtanShifted
    q11EdgeS001G038082F04AtanIndex_exact q11EdgeS001G038082F04AtanRatio_exact q11EdgeS001G038082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F04AtanSeries.lo = N3.frac (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65c41905cda84cea
  have hBridge5 : q11EdgeS001G038082F04AtanSeries.hi = N3.frac (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89f355febc73e5ae
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082F04AtanSeries.lo) = N3.frac (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082F04AtanSeries.hi) = N3.frac (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082F04AtanShifted.lo = N3.frac (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04f5f14802a5809c
  have hBridge17 : q11EdgeS001G038082F04AtanShifted.hi = N3.frac (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d227be49f0f63fff
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082F04AtanSeries.lo) = q11EdgeS001G038082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082F04AtanSeries.hi) = q11EdgeS001G038082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2959e9bd2ce25716 : q11EdgeS001G038082F04AtanPositive.lo = N3.frac (508163614266916994167622136387634935952699107058506683695905608545419292741273285950353633367799093964763422705883443506252549314507475809335071346027758734871011165895562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0da9c71dfebc67a5 : q11EdgeS001G038082F04AtanPositive.hi = N3.frac (508163614267215005023877397885385679854193802070003423783980977834530228881896429206580517586524238357125383542879754909427106457427451280637356076650415772951509528036076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F04AtanPositive_exact : atanP q11EdgeS001G038082F04AtanMagnitude = q11EdgeS001G038082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082F04AtanMagnitude q11EdgeS001G038082F04AtanReduced q11EdgeS001G038082F04AtanShifted q11EdgeS001G038082F04AtanPositive
    q11EdgeS001G038082F04AtanReduced_exact q11EdgeS001G038082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F04AtanMagnitude = N3.frac (8652758270651289110941) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (1 : Int) * 172556097175000000000 < (8652758270651289110941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8480202173476289110940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082F04AtanShifted.lo = N3.frac (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04f5f14802a5809c
  have hBridge24 : q11EdgeS001G038082F04AtanShifted.hi = N3.frac (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d227be49f0f63fff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (342546869502877883788278704573952194782281213963724584470480965108438990355639723439123416014509395087426618635027901904164686754999387480421461198100002474749 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508163614266916994167622136387634935952699107058506683695905608545419292741273285950353633367799093964763422705883443506252549314507475809335071346027758734871011165895562423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082F04AtanShifted.hi) = N3.frac (508163614266916994167622136387634935952699107058506683695905608545419292741273285950353633367799093964763422705883443506252549314507475809335071346027758734871011165895562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (342546869487253532293738631283062246978307181893470230371878852916542650561185294320114457770075716121343373808092140728559885316562481726797724388077295662339 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508163614267215005023877397885385679854193802070003423783980977834530228881896429206580517586524238357125383542879754909427106457427451280637356076650415772951509528036076361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082F04AtanShifted.lo) = N3.frac (508163614267215005023877397885385679854193802070003423783980977834530228881896429206580517586524238357125383542879754909427106457427451280637356076650415772951509528036076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082F04AtanPositive.lo = N3.frac (508163614266916994167622136387634935952699107058506683695905608545419292741273285950353633367799093964763422705883443506252549314507475809335071346027758734871011165895562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2959e9bd2ce25716
  have hBridge46 : q11EdgeS001G038082F04AtanPositive.hi = N3.frac (508163614267215005023877397885385679854193802070003423783980977834530228881896429206580517586524238357125383542879754909427106457427451280637356076650415772951509528036076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0da9c71dfebc67a5
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (508163614266916994167622136387634935952699107058506683695905608545419292741273285950353633367799093964763422705883443506252549314507475809335071346027758734871011165895562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508163614266916994167622136387634935952699107058506683695905608545419292741273285950353633367799093964763422705883443506252549314507475809335071346027758734871011165895562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082F04AtanShifted.hi) = q11EdgeS001G038082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (508163614267215005023877397885385679854193802070003423783980977834530228881896429206580517586524238357125383542879754909427106457427451280637356076650415772951509528036076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508163614267215005023877397885385679854193802070003423783980977834530228881896429206580517586524238357125383542879754909427106457427451280637356076650415772951509528036076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082F04AtanShifted.lo) = q11EdgeS001G038082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082F04AtanValue_exact : atanI q11EdgeS001G038082F04AtanArgument = q11EdgeS001G038082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082F04AtanArgument q11EdgeS001G038082F04AtanMagnitude q11EdgeS001G038082F04AtanPositive q11EdgeS001G038082F04AtanValue
    q11EdgeS001G038082F04AtanMagnitude_exact q11EdgeS001G038082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F04AtanArgument = N3.frac (8652758270651289110941) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (0 : Int) * 172556097175000000000 ≤ (8652758270651289110941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8652758270651289110941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082F04AtanPositive.lo = N3.frac (508163614266916994167622136387634935952699107058506683695905608545419292741273285950353633367799093964763422705883443506252549314507475809335071346027758734871011165895562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2959e9bd2ce25716
  have hBridge10 : q11EdgeS001G038082F04AtanPositive.hi = N3.frac (508163614267215005023877397885385679854193802070003423783980977834530228881896429206580517586524238357125383542879754909427106457427451280637356076650415772951509528036076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0da9c71dfebc67a5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1705184916592 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (508163614266916994167622136387634935952699107058506683695905608545419292741273285950353633367799093964763422705883443506252549314507475809335071346027758734871011165895562423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 241554195493631484462341867845618155094383023079400586729410496648325090349517315301293256553699325718076767458472671416922436402390045177101391187836041208901416527748661248 rfl
  have hInt13 : (508163614266916994167622136387634935952699107058506683695905608545419292741273285950353633367799093964763422705883443506252549314507475809335071346027758734871011165895562423 : Int) * 1099511627776 < ((1705184916592 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86112204356772316725978420806824520042502845729510198697866969298097902670590607642522079688123680412726989622696091691100210977853082667536794423860496391098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G038082F04AtanPositive.lo) = N3.frac (1705184916592) 1099511627776 := root129_rdn_cert (1705184916592 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1705184916594 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (508163614267215005023877397885385679854193802070003423783980977834530228881896429206580517586524238357125383542879754909427106457427451280637356076650415772951509528036076361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 241554197299369804430481769040512591476944882627832695344818378521641577961067907660647450698414300856250763789551846388769893179714776047210519542211076287319828135344603135 rfl
  have hInt17 : (508163614267215005023877397885385679854193802070003423783980977834530228881896429206580517586524238357125383542879754909427106457427451280637356076650415772951509528036076361 : Int) * 1099511627776 ≤ (1705184916594 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86112202551033996757838519611930083659940986181078090082459087424781415059040015283167885543408705274552993291616916719252754200528351797427666069485461312680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G038082F04AtanPositive.hi) = N3.frac (1705184916594) 1099511627776 := root129_rup_cert (1705184916594 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082F04AtanValue.lo = N3.frac (106574057287) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G038082F04AtanValue.hi = N3.frac (852592458297) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705184916592 : Int) * 68719476736 = (106574057287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082F04AtanPositive.lo) = q11EdgeS001G038082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705184916594 : Int) * 549755813888 = (852592458297 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082F04AtanPositive.hi) = q11EdgeS001G038082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082F04 : EV := ⟨⟨((7297089669973 : Rat) / 1099511627776), ((912136208777 : Rat) / 137438953472)⟩, ⟨((530873383145 : Rat) / 274877906944), ((2123493532615 : Rat) / 1099511627776)⟩, ⟨((106574057287 : Rat) / 68719476736), ((852592458297 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G038082F04AtU_exact : edge q11EdgeS001G038082F04U q11EdgeS001G038082Y = q11EdgeS001G038082F04 := by
  refine q11Edge082_exact q11EdgeS001G038082F04U q11EdgeS001G038082Y q11EdgeS001G038082F04LogArgument q11EdgeS001G038082F04AtanArgument q11EdgeS001G038082F04LogValue q11EdgeS001G038082F04AtanValue q11EdgeS001G038082F04
    q11EdgeS001G038082F04LogArgument_exact q11EdgeS001G038082F04AtanArgument_exact q11EdgeS001G038082F04LogValue_exact q11EdgeS001G038082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F04U = N3.frac (8652758270651289110941) (1254542340027424045000) := rfl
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
  have hInt18 : (0 : Int) * 1254542340027424045000 ≤ (8652758270651289110941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8652758270651289110941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082F04LogValue.lo = N3.frac (530873383145) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G038082F04LogValue.hi = N3.frac (2123493532615) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (530873383145 : Int) * (274877906944 : Int) = (530873383145 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.lo) = N3.frac (530873383145) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2123493532615 : Int) * (1099511627776 : Int) = (2123493532615 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.hi) = N3.frac (2123493532615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082F04AtanValue.lo = N3.frac (106574057287) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G038082F04AtanValue.hi = N3.frac (852592458297) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((530873383145 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255995476201 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.lo) - (1 : Rat)) = N3.frac (255995476201) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8652758270651289110941 : Int) * (255995476201 : Int) * (344845972599366273049538068480000 : Int) = (2215066973947517998369867214215141 : Int) * 1254542340027424045000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.lo) - (1 : Rat))) = N3.frac (2215066973947517998369867214215141) (344845972599366273049538068480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269410916093254900819951616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (106574057287 : Int) * (269410916093254900819951616 : Int) = (57468760579842465200703125 : Int) * 250908468005484809 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082F04AtanValue.lo) = N3.frac (57468760579842465200703125) (269410916093254900819951616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269410916093254900819951616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344845972599366273049538068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2215066973947517998369867214215141 : Int) * 269410916093254900819951616 + (57468760579842465200703125 : Int) * 344845972599366273049538068480000) * (344845972599366273049538068480000 : Int) = (2288626987489716353826767214215141 : Int) * 344845972599366273049538068480000 * 269410916093254900819951616 := rfl
  have hBridge57 : ((q11EdgeS001G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F04AtanValue.lo)) = N3.frac (2288626987489716353826767214215141) (344845972599366273049538068480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2123493532615 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1023981904839 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.hi) - (1 : Rat)) = N3.frac (1023981904839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8652758270651289110941 : Int) * (1023981904839 : Int) * (1379383890397465092198152273920000 : Int) = (8860267896092918532952263975743499 : Int) * 1254542340027424045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.hi) - (1 : Rat))) = N3.frac (8860267896092918532952263975743499) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (852592458297 : Int) * (2155287328746039206559612928 : Int) = (459750084639278959409296875 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082F04AtanValue.hi) = N3.frac (459750084639278959409296875) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8860267896092918532952263975743499 : Int) * 2155287328746039206559612928 + (459750084639278959409296875 : Int) * 1379383890397465092198152273920000) * (1379383890397465092198152273920000 : Int) = (9154507950262057066974213975743499 : Int) * 1379383890397465092198152273920000 * 2155287328746039206559612928 := rfl
  have hBridge77 : ((q11EdgeS001G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F04AtanValue.hi)) = N3.frac (9154507950262057066974213975743499) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344845972599366273049538068480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7297089669973 : Int) * 344845972599366273049538068480000 ≤ (2288626987489716353826767214215141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273377900595638016695493424316416 rfl
  have hInt80 : (2288626987489716353826767214215141 : Int) * 1099511627776 < ((7297089669973 : Int)+1) * 344845972599366273049538068480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71468072003728256354044644163583 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F04AtanValue.lo))) = N3.frac (7297089669973) 1099511627776 := root129_rdn_cert (7297089669973 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1379383890397465092198152273920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7297089670216 : Int)-1) * 1379383890397465092198152273920000 < (9154507950262057066974213975743499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645356578832713556618020047028223 rfl
  have hInt84 : (9154507950262057066974213975743499 : Int) * 1099511627776 ≤ (7297089670216 : Int) * 1379383890397465092198152273920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 734027311564751535580132226891776 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F04AtanValue.hi))) = N3.frac (7297089670216) 1099511627776 := root129_rup_cert (7297089670216 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082F04.g.lo = N3.frac (7297089669973) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7297089669973 : Int) * 1099511627776 = (7297089669973 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F04AtanValue.lo))) = q11EdgeS001G038082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082F04.g.hi = N3.frac (912136208777) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7297089670216 : Int) * 137438953472 = (912136208777 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F04AtanValue.hi))) = q11EdgeS001G038082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082F04.l.lo = N3.frac (530873383145) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (530873383145 : Int) * 274877906944 = (530873383145 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.lo) = q11EdgeS001G038082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082F04.l.hi = N3.frac (2123493532615) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2123493532615 : Int) * 1099511627776 = (2123493532615 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F04LogValue.hi) = q11EdgeS001G038082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082F04.a.lo = N3.frac (106574057287) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106574057287 : Int) * 68719476736 = (106574057287 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G038082F04AtanValue.lo = q11EdgeS001G038082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082F04.a.hi = N3.frac (852592458297) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852592458297 : Int) * 549755813888 = (852592458297 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G038082F04AtanValue.hi = q11EdgeS001G038082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082F04_exact : edge (q11EdgeS001G038082X + frequencyEdge 4) q11EdgeS001G038082Y = q11EdgeS001G038082F04 := by
  rw [q11EdgeS001G038082F04U_exact]
  exact q11EdgeS001G038082F04AtU_exact

end Li2Lean.P0.Q11Data
end
