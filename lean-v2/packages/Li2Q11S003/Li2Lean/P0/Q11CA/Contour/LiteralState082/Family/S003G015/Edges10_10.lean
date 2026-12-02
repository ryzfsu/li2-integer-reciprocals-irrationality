/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G015.Coordinates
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
def q11EdgeS003G015082F01U : Rat := ((19632092150254481989381 : Rat) / 5074153319198756845000)
def q11EdgeS003G015082F01LogArgument : Rat := ((387363379302134654086473488001219311396763161 : Rat) / 25747031906735761170500941393434354025000000)
def q11EdgeS003G015082F01AtanArgument : Rat := ((19632092150254481989381 : Rat) / 1394394888850000000000)
theorem q11EdgeS003G015082F01U_exact : q11EdgeS003G015082X + frequencyEdge 1 = q11EdgeS003G015082F01U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 2 + (3 : Int) * 5074153319198756845000) * (5074153319198756845000 : Int) = (19632092150254481989381 : Int) * 5074153319198756845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G015082X + frequencyEdge 1) = N3.frac (19632092150254481989381) (5074153319198756845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082F01U = N3.frac (19632092150254481989381) (5074153319198756845000) := rfl
  have hInt9 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19632092150254481989381 : Int) * 5074153319198756845000 = (19632092150254481989381 : Int) * 5074153319198756845000 := rfl
  have hBridge12 : (q11EdgeS003G015082X + frequencyEdge 1) = q11EdgeS003G015082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082F01LogArgument_exact : q11EdgeS003G015082F01U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082F01LogArgument := by
  have hBridge1 : q11EdgeS003G015082F01U = N3.frac (19632092150254481989381) (5074153319198756845000) := rfl
  have hInt2 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19632092150254481989381 : Int) * (19632092150254481989381 : Int) * (25747031906735761170500941393434354025000000 : Int) = (385419042196083650232150988001219311396763161 : Int) * 5074153319198756845000 * 5074153319198756845000 := rfl
  have hBridge6 : (q11EdgeS003G015082F01U * q11EdgeS003G015082F01U) = N3.frac (385419042196083650232150988001219311396763161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01U ^ 2) = (q11EdgeS003G015082F01U * q11EdgeS003G015082F01U) := pow_two q11EdgeS003G015082F01U
  have hBridge8 : (q11EdgeS003G015082F01U ^ 2) = N3.frac (385419042196083650232150988001219311396763161) (25747031906735761170500941393434354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt10 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278878977770000000 : Int) * (278878977770000000 : Int) * (1029881276269430446820037655737374161 : Int) = (77773484242040154172900000000000000 : Int) * 1014830663839751369 * 1014830663839751369 := rfl
  have hBridge14 : (q11EdgeS003G015082Y * q11EdgeS003G015082Y) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G015082Y ^ 2) = (q11EdgeS003G015082Y * q11EdgeS003G015082Y) := pow_two q11EdgeS003G015082Y
  have hBridge16 : (q11EdgeS003G015082Y ^ 2) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := hBridge15.trans hBridge14
  have hInt17 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((385419042196083650232150988001219311396763161 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 25747031906735761170500941393434354025000000) * (25747031906735761170500941393434354025000000 : Int) = (387363379302134654086473488001219311396763161 : Int) * 25747031906735761170500941393434354025000000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082F01U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (387363379302134654086473488001219311396763161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082F01LogArgument = N3.frac (387363379302134654086473488001219311396763161) (25747031906735761170500941393434354025000000) := rfl
  have hInt23 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (387363379302134654086473488001219311396763161 : Int) * 25747031906735761170500941393434354025000000 = (387363379302134654086473488001219311396763161 : Int) * 25747031906735761170500941393434354025000000 := rfl
  have hBridge26 : ((q11EdgeS003G015082F01U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082F01AtanArgument_exact : q11EdgeS003G015082F01U / q11EdgeS003G015082Y = q11EdgeS003G015082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G015082F01U = N3.frac (19632092150254481989381) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19632092150254481989381 : Int) * 1014830663839751369 * (1394394888850000000000 : Int) = (19632092150254481989381 : Int) * 5074153319198756845000 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082F01U / q11EdgeS003G015082Y) = N3.frac (19632092150254481989381) (1394394888850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082F01AtanArgument = N3.frac (19632092150254481989381) (1394394888850000000000) := rfl
  have hInt10 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19632092150254481989381 : Int) * 1394394888850000000000 = (19632092150254481989381 : Int) * 1394394888850000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082F01U / q11EdgeS003G015082Y) = q11EdgeS003G015082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082F01LogK : Int := 4
def q11EdgeS003G015082F01LogDown : Rat := ((1033882617179 : Rat) / 1099511627776)
def q11EdgeS003G015082F01LogUp : Rat := ((258470654295 : Rat) / 274877906944)
def q11EdgeS003G015082F01LogY : Rat := ((-65629010597 : Rat) / 2133394244955)
theorem q11EdgeS003G015082F01LogK_exact : logRed q11EdgeS003G015082F01LogArgument = q11EdgeS003G015082F01LogK := by
  have hBridge1 : q11EdgeS003G015082F01LogArgument = N3.frac (387363379302134654086473488001219311396763161) (25747031906735761170500941393434354025000000) := rfl
  have hInt2 : (25747031906735761170500941393434354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9532906890789539615248708619607966134686441 : Int) * 387363379302134654086473488001219311396763161 + (-143422319169254731869147910878630562367830123 : Int) * 25747031906735761170500941393434354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082F01LogArgument.num = (387363379302134654086473488001219311396763161 : Int) ∧ q11EdgeS003G015082F01LogArgument.den = (25747031906735761170500941393434354025000000 : Nat) := N3.canonical hInt2 (9532906890789539615248708619607966134686441) (-143422319169254731869147910878630562367830123) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 387363379302134654086473488001219311396763161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (387363379302134654086473488001219311396763161 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 387363379302134654086473488001219311396763161 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25747031906735761170500941393434354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25747031906735761170500941393434354025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25747031906735761170500941393434354025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (411952510507772178728015062294949664400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (387363379302134654086473488001219311396763161 : Int) * 1 * (411952510507772178728015062294949664400000000 : Int) = (387363379302134654086473488001219311396763161 : Int) * 25747031906735761170500941393434354025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082F01LogArgument / pow2z (4 : Int)) = N3.frac (387363379302134654086473488001219311396763161) (411952510507772178728015062294949664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (411952510507772178728015062294949664400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411952510507772178728015062294949664399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (387363379302134654086473488001219311396763161 : Int) * 3 ≤ (4 : Int) * 411952510507772178728015062294949664400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485719904124684752652639785176140723409710517 rfl
  have hBridge42 : (q11EdgeS003G015082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (411952510507772178728015062294949664400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411952510507772178728015062294949664399999999 rfl
  have hInt45 : (2 : Int) * 411952510507772178728015062294949664400000000 ≤ (387363379302134654086473488001219311396763161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338185116890859604803390339413758605390289483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G015082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G015082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 387363379302134654086473488001219311396763161 : Int) - (Nat.log2 25747031906735761170500941393434354025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G015082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G015082F01LogDown_exact : rdn (q11EdgeS003G015082F01LogArgument / pow2z q11EdgeS003G015082F01LogK) = q11EdgeS003G015082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G015082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G015082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F01LogArgument = N3.frac (387363379302134654086473488001219311396763161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411952510507772178728015062294949664400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (387363379302134654086473488001219311396763161 : Int) * 1 * (411952510507772178728015062294949664400000000 : Int) = (387363379302134654086473488001219311396763161 : Int) * 25747031906735761170500941393434354025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F01LogArgument / pow2z q11EdgeS003G015082F01LogK) = N3.frac (387363379302134654086473488001219311396763161) (411952510507772178728015062294949664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (411952510507772178728015062294949664400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1033882617179 : Int) * 411952510507772178728015062294949664400000000 ≤ (387363379302134654086473488001219311396763161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67182062153991242453768682681166601061159936 rfl
  have hInt18 : (387363379302134654086473488001219311396763161 : Int) * 1099511627776 < ((1033882617179 : Int)+1) * 411952510507772178728015062294949664400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344770448353780936274246379613783063338840063 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082F01LogArgument / pow2z q11EdgeS003G015082F01LogK)) = N3.frac (1033882617179) 1099511627776 := root129_rdn_cert (1033882617179 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082F01LogDown = N3.frac (1033882617179) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1033882617179 : Int) * 1099511627776 = (1033882617179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082F01LogArgument / pow2z q11EdgeS003G015082F01LogK)) = q11EdgeS003G015082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082F01LogUp_exact : rup (q11EdgeS003G015082F01LogArgument / pow2z q11EdgeS003G015082F01LogK) = q11EdgeS003G015082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G015082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G015082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F01LogArgument = N3.frac (387363379302134654086473488001219311396763161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411952510507772178728015062294949664400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (387363379302134654086473488001219311396763161 : Int) * 1 * (411952510507772178728015062294949664400000000 : Int) = (387363379302134654086473488001219311396763161 : Int) * 25747031906735761170500941393434354025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F01LogArgument / pow2z q11EdgeS003G015082F01LogK) = N3.frac (387363379302134654086473488001219311396763161) (411952510507772178728015062294949664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (411952510507772178728015062294949664400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1033882617180 : Int)-1) * 411952510507772178728015062294949664400000000 < (387363379302134654086473488001219311396763161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67182062153991242453768682681166601061159935 rfl
  have hInt18 : (387363379302134654086473488001219311396763161 : Int) * 1099511627776 ≤ (1033882617180 : Int) * 411952510507772178728015062294949664400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344770448353780936274246379613783063338840064 rfl
  have hBridge19 : (rup (q11EdgeS003G015082F01LogArgument / pow2z q11EdgeS003G015082F01LogK)) = N3.frac (1033882617180) 1099511627776 := root129_rup_cert (1033882617180 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082F01LogUp = N3.frac (258470654295) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1033882617180 : Int) * 274877906944 = (258470654295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082F01LogArgument / pow2z q11EdgeS003G015082F01LogK)) = q11EdgeS003G015082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082F01LogY_exact : logCoordinate q11EdgeS003G015082F01LogDown = q11EdgeS003G015082F01LogY := by
  have hBridge1 : q11EdgeS003G015082F01LogDown = N3.frac (1033882617179) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1033882617179 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-65629010597 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082F01LogDown - (1 : Rat)) = N3.frac (-65629010597) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1033882617179 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2133394244955 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082F01LogDown + (1 : Rat)) = N3.frac (2133394244955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-65629010597 : Int) * 1099511627776 * (2133394244955 : Int) = (-65629010597 : Int) * 1099511627776 * (2133394244955 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082F01LogDown - (1 : Rat)) / (q11EdgeS003G015082F01LogDown + (1 : Rat))) = N3.frac (-65629010597) (2133394244955) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082F01LogDown = ((q11EdgeS003G015082F01LogDown - (1 : Rat)) / (q11EdgeS003G015082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082F01LogDown = N3.frac (-65629010597) (2133394244955) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt23 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-65629010597 : Int) * 2133394244955 = (-65629010597 : Int) * 2133394244955 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082F01LogDown = q11EdgeS003G015082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082F01LogH0 : Rat := ((150431564035458376775890327433822853793596674074555976670649619417338565234293612501785322387416626667067647910608335325716668 : Rat) / 150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125)
def q11EdgeS003G015082F01LogH1 : Rat := ((11020089362604744848474283744929840730359870188954829513755171816964921807378468216398226204049884527 : Rat) / 33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125)
def q11EdgeS003G015082F01LogH2 : Rat := ((1452918049394528764325307234318523114028485256253885491052892556152705167328 : Rat) / 7259679374336348976109909134512394927604874124267874413209640627660296203125)
def q11EdgeS003G015082F01LogH3 : Rat := ((228032607042018121355781603685395034227382096109767 : Rat) / 1595053307521352653463940262138191188062311773248125)
def q11EdgeS003G015082F01LogH4 : Rat := ((5567093950196192246348884 : Rat) / 50065081048478259972472275)
def q11EdgeS003G015082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082F01LogP1 : Rat := ((4307167031941138296409 : Rat) / 4551371004407114542952025)
def q11EdgeS003G015082F01LogP2 : Rat := ((18551687841040634645694442276325634742295281 : Rat) / 20714978019757826668362860547249236208601451600625)
def q11EdgeS003G015082F01LogP3 : Rat := ((79905218255793494167480009956715416492862911503580075498779945929 : Rat) / 94281550316056480209219599149511622436426936678803563807917410748835015625)
def q11EdgeS003G015082F01LogP4 : Rat := ((344165121751414923805907506732403993266718284138210641696494944788788826068592194868961 : Rat) / 429110314359049889916271619163742430974508695536647280519712597288271652380582354887894374500390625)
def q11EdgeS003G015082F01LogP5 : Rat := ((1482376665951702313786704567809211348627514375465179075940464104480270444028834874412166051684719106531861049 : Rat) / 1953040242465801563460595001766075838492834251037876261039800208403973571173574643834670941676885373329688150001703134765625)
def q11EdgeS003G015082F01LogP6 : Rat := ((6384843904505993894298749070875661709661616807467302864031268532087081473284105894455998763291297565335989045624963810936163673041 : Rat) / 8889010729999089783230794878630095164826330984633471456770820104993227283254041929792975876553638809642654082279706001923136992872943126093994140625)
theorem q11EdgeS003G015082F01LogH6_exact : hsum (q11EdgeS003G015082F01LogY ^ 2) 6 0 = q11EdgeS003G015082F01LogH6 := by
  have hBridge1 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt2 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge6 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge8 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082F01LogH5_exact : hsum (q11EdgeS003G015082F01LogY ^ 2) 5 1 = q11EdgeS003G015082F01LogH5 := by
  have hBridge1 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt2 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge6 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge8 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4307167031941138296409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4551371004407114542952025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH6)) = q11EdgeS003G015082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F01LogY ^ 2) 5 0 q11EdgeS003G015082F01LogH6 q11EdgeS003G015082F01LogH5 q11EdgeS003G015082F01LogH6_exact hBridge32
theorem q11EdgeS003G015082F01LogH4_exact : hsum (q11EdgeS003G015082F01LogY ^ 2) 4 2 = q11EdgeS003G015082F01LogH4 := by
  have hBridge1 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt2 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge6 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge8 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F01LogH4 = N3.frac (5567093950196192246348884) (50065081048478259972472275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50065081048478259972472275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4307167031941138296409 : Int) * (1 : Int) * (50065081048478259972472275 : Int) = (4307167031941138296409 : Int) * 4551371004407114542952025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH5) = N3.frac (4307167031941138296409) (50065081048478259972472275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50065081048478259972472275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50065081048478259972472275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50065081048478259972472275 + (4307167031941138296409 : Int) * 9) * (50065081048478259972472275 : Int) = (5567093950196192246348884 : Int) * 9 * 50065081048478259972472275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH5)) = N3.frac (5567093950196192246348884) (50065081048478259972472275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50065081048478259972472275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50065081048478259972472275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5567093950196192246348884 : Int) * 50065081048478259972472275 = (5567093950196192246348884 : Int) * 50065081048478259972472275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH5)) = q11EdgeS003G015082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F01LogY ^ 2) 4 1 q11EdgeS003G015082F01LogH5 q11EdgeS003G015082F01LogH4 q11EdgeS003G015082F01LogH5_exact hBridge32
theorem q11EdgeS003G015082F01LogH3_exact : hsum (q11EdgeS003G015082F01LogY ^ 2) 3 3 = q11EdgeS003G015082F01LogH3 := by
  have hBridge1 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt2 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge6 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge8 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F01LogH3 = N3.frac (228032607042018121355781603685395034227382096109767) (1595053307521352653463940262138191188062311773248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F01LogH4 = N3.frac (5567093950196192246348884) (50065081048478259972472275) := rfl
  have hInt19 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50065081048478259972472275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (227864758217336093351991466019741598294615967606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4307167031941138296409 : Int) * (5567093950196192246348884 : Int) * (227864758217336093351991466019741598294615967606875 : Int) = (23978403526004000541448237950490847538018357556 : Int) * 4551371004407114542952025 * 50065081048478259972472275 := rfl
  have hBridge23 : ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH4) = N3.frac (23978403526004000541448237950490847538018357556) (227864758217336093351991466019741598294615967606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (227864758217336093351991466019741598294615967606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1595053307521352653463940262138191188062311773248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 227864758217336093351991466019741598294615967606875 + (23978403526004000541448237950490847538018357556 : Int) * 7) * (1595053307521352653463940262138191188062311773248125 : Int) = (228032607042018121355781603685395034227382096109767 : Int) * 7 * 227864758217336093351991466019741598294615967606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH4)) = N3.frac (228032607042018121355781603685395034227382096109767) (1595053307521352653463940262138191188062311773248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1595053307521352653463940262138191188062311773248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1595053307521352653463940262138191188062311773248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228032607042018121355781603685395034227382096109767 : Int) * 1595053307521352653463940262138191188062311773248125 = (228032607042018121355781603685395034227382096109767 : Int) * 1595053307521352653463940262138191188062311773248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH4)) = q11EdgeS003G015082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F01LogY ^ 2) 3 2 q11EdgeS003G015082F01LogH4 q11EdgeS003G015082F01LogH3 q11EdgeS003G015082F01LogH4_exact hBridge32
theorem q11EdgeS003G015082F01LogH2_exact : hsum (q11EdgeS003G015082F01LogY ^ 2) 2 4 = q11EdgeS003G015082F01LogH2 := by
  have hBridge1 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt2 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge6 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge8 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F01LogH2 = N3.frac (1452918049394528764325307234318523114028485256253885491052892556152705167328) (7259679374336348976109909134512394927604874124267874413209640627660296203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F01LogH3 = N3.frac (228032607042018121355781603685395034227382096109767) (1595053307521352653463940262138191188062311773248125) := rfl
  have hInt19 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1595053307521352653463940262138191188062311773248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7259679374336348976109909134512394927604874124267874413209640627660296203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4307167031941138296409 : Int) * (228032607042018121355781603685395034227382096109767 : Int) * (7259679374336348976109909134512394927604874124267874413209640627660296203125 : Int) = (982174527258969103325407416044128507510431400310608410964430620645926703 : Int) * 4551371004407114542952025 * 1595053307521352653463940262138191188062311773248125 := rfl
  have hBridge23 : ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH3) = N3.frac (982174527258969103325407416044128507510431400310608410964430620645926703) (7259679374336348976109909134512394927604874124267874413209640627660296203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7259679374336348976109909134512394927604874124267874413209640627660296203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7259679374336348976109909134512394927604874124267874413209640627660296203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7259679374336348976109909134512394927604874124267874413209640627660296203125 + (982174527258969103325407416044128507510431400310608410964430620645926703 : Int) * 5) * (7259679374336348976109909134512394927604874124267874413209640627660296203125 : Int) = (1452918049394528764325307234318523114028485256253885491052892556152705167328 : Int) * 5 * 7259679374336348976109909134512394927604874124267874413209640627660296203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH3)) = N3.frac (1452918049394528764325307234318523114028485256253885491052892556152705167328) (7259679374336348976109909134512394927604874124267874413209640627660296203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7259679374336348976109909134512394927604874124267874413209640627660296203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7259679374336348976109909134512394927604874124267874413209640627660296203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1452918049394528764325307234318523114028485256253885491052892556152705167328 : Int) * 7259679374336348976109909134512394927604874124267874413209640627660296203125 = (1452918049394528764325307234318523114028485256253885491052892556152705167328 : Int) * 7259679374336348976109909134512394927604874124267874413209640627660296203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH3)) = q11EdgeS003G015082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F01LogY ^ 2) 2 3 q11EdgeS003G015082F01LogH3 q11EdgeS003G015082F01LogH2 q11EdgeS003G015082F01LogH3_exact hBridge32
theorem q11EdgeS003G015082F01LogH1_exact : hsum (q11EdgeS003G015082F01LogY ^ 2) 1 5 = q11EdgeS003G015082F01LogH1 := by
  have hBridge1 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt2 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge6 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge8 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F01LogH1 = N3.frac (11020089362604744848474283744929840730359870188954829513755171816964921807378468216398226204049884527) (33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F01LogH2 = N3.frac (1452918049394528764325307234318523114028485256253885491052892556152705167328) (7259679374336348976109909134512394927604874124267874413209640627660296203125) := rfl
  have hInt19 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7259679374336348976109909134512394927604874124267874413209640627660296203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4307167031941138296409 : Int) * (1452918049394528764325307234318523114028485256253885491052892556152705167328 : Int) * (33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 : Int) = (6257960722464340623312186393785002014147003514215980415881819899282729610187774275603925206525152 : Int) * 4551371004407114542952025 * 7259679374336348976109909134512394927604874124267874413209640627660296203125 := rfl
  have hBridge23 : ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH2) = N3.frac (6257960722464340623312186393785002014147003514215980415881819899282729610187774275603925206525152) (33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 + (6257960722464340623312186393785002014147003514215980415881819899282729610187774275603925206525152 : Int) * 3) * (33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 : Int) = (11020089362604744848474283744929840730359870188954829513755171816964921807378468216398226204049884527 : Int) * 3 * 33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH2)) = N3.frac (11020089362604744848474283744929840730359870188954829513755171816964921807378468216398226204049884527) (33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11020089362604744848474283744929840730359870188954829513755171816964921807378468216398226204049884527 : Int) * 33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 = (11020089362604744848474283744929840730359870188954829513755171816964921807378468216398226204049884527 : Int) * 33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH2)) = q11EdgeS003G015082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F01LogY ^ 2) 1 4 q11EdgeS003G015082F01LogH2 q11EdgeS003G015082F01LogH1 q11EdgeS003G015082F01LogH2_exact hBridge32
theorem q11EdgeS003G015082F01LogH0_exact : hsum (q11EdgeS003G015082F01LogY ^ 2) 0 6 = q11EdgeS003G015082F01LogH0 := by
  have hBridge1 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt2 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge6 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge8 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F01LogH0 = N3.frac (150431564035458376775890327433822853793596674074555976670649619417338565234293612501785322387416626667067647910608335325716668) (150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F01LogH1 = N3.frac (11020089362604744848474283744929840730359870188954829513755171816964921807378468216398226204049884527) (33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125) := rfl
  have hInt19 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4307167031941138296409 : Int) * (11020089362604744848474283744929840730359870188954829513755171816964921807378468216398226204049884527 : Int) * (150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 : Int) = (47465365591656389424512297835014229648436744639504570585003370232600253928364926515659878296452920681660360477193948763543 : Int) * 4551371004407114542952025 * 33041494205646841523552914675608167185037169556321840600017869991196917233304841326367866836530078125 := rfl
  have hBridge23 : ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH1) = N3.frac (47465365591656389424512297835014229648436744639504570585003370232600253928364926515659878296452920681660360477193948763543) (150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 + (47465365591656389424512297835014229648436744639504570585003370232600253928364926515659878296452920681660360477193948763543 : Int) * 1) * (150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 : Int) = (150431564035458376775890327433822853793596674074555976670649619417338565234293612501785322387416626667067647910608335325716668 : Int) * 1 * 150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH1)) = N3.frac (150431564035458376775890327433822853793596674074555976670649619417338565234293612501785322387416626667067647910608335325716668) (150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150431564035458376775890327433822853793596674074555976670649619417338565234293612501785322387416626667067647910608335325716668 : Int) * 150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 = (150431564035458376775890327433822853793596674074555976670649619417338565234293612501785322387416626667067647910608335325716668 : Int) * 150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082F01LogY ^ 2) * q11EdgeS003G015082F01LogH1)) = q11EdgeS003G015082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F01LogY ^ 2) 0 5 q11EdgeS003G015082F01LogH1 q11EdgeS003G015082F01LogH0 q11EdgeS003G015082F01LogH1_exact hBridge32
theorem q11EdgeS003G015082F01LogP0_exact : (q11EdgeS003G015082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082F01LogP0 := by
  have hBridge1 : q11EdgeS003G015082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082F01LogP1_exact : (q11EdgeS003G015082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082F01LogP1 := by
  have hBridge1 : q11EdgeS003G015082F01LogP1 = N3.frac (4307167031941138296409) (4551371004407114542952025) := rfl
  have hBridge2 : q11EdgeS003G015082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt4 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge8 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge10 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4307167031941138296409 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 1 * 4551371004407114542952025 := rfl
  have hBridge15 : (q11EdgeS003G015082F01LogP0 * (q11EdgeS003G015082F01LogY ^ 2)) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4307167031941138296409 : Int) * 4551371004407114542952025 = (4307167031941138296409 : Int) * 4551371004407114542952025 := rfl
  have hBridge19 : (q11EdgeS003G015082F01LogP0 * (q11EdgeS003G015082F01LogY ^ 2)) = q11EdgeS003G015082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F01LogY ^ 2) 0 q11EdgeS003G015082F01LogP0 q11EdgeS003G015082F01LogP1 q11EdgeS003G015082F01LogP0_exact hBridge19
theorem q11EdgeS003G015082F01LogP2_exact : (q11EdgeS003G015082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082F01LogP2 := by
  have hBridge1 : q11EdgeS003G015082F01LogP2 = N3.frac (18551687841040634645694442276325634742295281) (20714978019757826668362860547249236208601451600625) := rfl
  have hBridge2 : q11EdgeS003G015082F01LogP1 = N3.frac (4307167031941138296409) (4551371004407114542952025) := rfl
  have hBridge3 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt4 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge8 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge10 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge9.trans hBridge8
  have hInt11 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20714978019757826668362860547249236208601451600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4307167031941138296409 : Int) * (4307167031941138296409 : Int) * (20714978019757826668362860547249236208601451600625 : Int) = (18551687841040634645694442276325634742295281 : Int) * 4551371004407114542952025 * 4551371004407114542952025 := rfl
  have hBridge15 : (q11EdgeS003G015082F01LogP1 * (q11EdgeS003G015082F01LogY ^ 2)) = N3.frac (18551687841040634645694442276325634742295281) (20714978019757826668362860547249236208601451600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20714978019757826668362860547249236208601451600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20714978019757826668362860547249236208601451600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18551687841040634645694442276325634742295281 : Int) * 20714978019757826668362860547249236208601451600625 = (18551687841040634645694442276325634742295281 : Int) * 20714978019757826668362860547249236208601451600625 := rfl
  have hBridge19 : (q11EdgeS003G015082F01LogP1 * (q11EdgeS003G015082F01LogY ^ 2)) = q11EdgeS003G015082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F01LogY ^ 2) 1 q11EdgeS003G015082F01LogP1 q11EdgeS003G015082F01LogP2 q11EdgeS003G015082F01LogP1_exact hBridge19
theorem q11EdgeS003G015082F01LogP3_exact : (q11EdgeS003G015082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082F01LogP3 := by
  have hBridge1 : q11EdgeS003G015082F01LogP3 = N3.frac (79905218255793494167480009956715416492862911503580075498779945929) (94281550316056480209219599149511622436426936678803563807917410748835015625) := rfl
  have hBridge2 : q11EdgeS003G015082F01LogP2 = N3.frac (18551687841040634645694442276325634742295281) (20714978019757826668362860547249236208601451600625) := rfl
  have hBridge3 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt4 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge8 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge10 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge9.trans hBridge8
  have hInt11 : (20714978019757826668362860547249236208601451600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94281550316056480209219599149511622436426936678803563807917410748835015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18551687841040634645694442276325634742295281 : Int) * (4307167031941138296409 : Int) * (94281550316056480209219599149511622436426936678803563807917410748835015625 : Int) = (79905218255793494167480009956715416492862911503580075498779945929 : Int) * 20714978019757826668362860547249236208601451600625 * 4551371004407114542952025 := rfl
  have hBridge15 : (q11EdgeS003G015082F01LogP2 * (q11EdgeS003G015082F01LogY ^ 2)) = N3.frac (79905218255793494167480009956715416492862911503580075498779945929) (94281550316056480209219599149511622436426936678803563807917410748835015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94281550316056480209219599149511622436426936678803563807917410748835015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94281550316056480209219599149511622436426936678803563807917410748835015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79905218255793494167480009956715416492862911503580075498779945929 : Int) * 94281550316056480209219599149511622436426936678803563807917410748835015625 = (79905218255793494167480009956715416492862911503580075498779945929 : Int) * 94281550316056480209219599149511622436426936678803563807917410748835015625 := rfl
  have hBridge19 : (q11EdgeS003G015082F01LogP2 * (q11EdgeS003G015082F01LogY ^ 2)) = q11EdgeS003G015082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F01LogY ^ 2) 2 q11EdgeS003G015082F01LogP2 q11EdgeS003G015082F01LogP3 q11EdgeS003G015082F01LogP2_exact hBridge19
theorem q11EdgeS003G015082F01LogP4_exact : (q11EdgeS003G015082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082F01LogP4 := by
  have hBridge1 : q11EdgeS003G015082F01LogP4 = N3.frac (344165121751414923805907506732403993266718284138210641696494944788788826068592194868961) (429110314359049889916271619163742430974508695536647280519712597288271652380582354887894374500390625) := rfl
  have hBridge2 : q11EdgeS003G015082F01LogP3 = N3.frac (79905218255793494167480009956715416492862911503580075498779945929) (94281550316056480209219599149511622436426936678803563807917410748835015625) := rfl
  have hBridge3 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt4 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge8 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge10 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge9.trans hBridge8
  have hInt11 : (94281550316056480209219599149511622436426936678803563807917410748835015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429110314359049889916271619163742430974508695536647280519712597288271652380582354887894374500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79905218255793494167480009956715416492862911503580075498779945929 : Int) * (4307167031941138296409 : Int) * (429110314359049889916271619163742430974508695536647280519712597288271652380582354887894374500390625 : Int) = (344165121751414923805907506732403993266718284138210641696494944788788826068592194868961 : Int) * 94281550316056480209219599149511622436426936678803563807917410748835015625 * 4551371004407114542952025 := rfl
  have hBridge15 : (q11EdgeS003G015082F01LogP3 * (q11EdgeS003G015082F01LogY ^ 2)) = N3.frac (344165121751414923805907506732403993266718284138210641696494944788788826068592194868961) (429110314359049889916271619163742430974508695536647280519712597288271652380582354887894374500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429110314359049889916271619163742430974508695536647280519712597288271652380582354887894374500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429110314359049889916271619163742430974508695536647280519712597288271652380582354887894374500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344165121751414923805907506732403993266718284138210641696494944788788826068592194868961 : Int) * 429110314359049889916271619163742430974508695536647280519712597288271652380582354887894374500390625 = (344165121751414923805907506732403993266718284138210641696494944788788826068592194868961 : Int) * 429110314359049889916271619163742430974508695536647280519712597288271652380582354887894374500390625 := rfl
  have hBridge19 : (q11EdgeS003G015082F01LogP3 * (q11EdgeS003G015082F01LogY ^ 2)) = q11EdgeS003G015082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F01LogY ^ 2) 3 q11EdgeS003G015082F01LogP3 q11EdgeS003G015082F01LogP4 q11EdgeS003G015082F01LogP3_exact hBridge19
theorem q11EdgeS003G015082F01LogP5_exact : (q11EdgeS003G015082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082F01LogP5 := by
  have hBridge1 : q11EdgeS003G015082F01LogP5 = N3.frac (1482376665951702313786704567809211348627514375465179075940464104480270444028834874412166051684719106531861049) (1953040242465801563460595001766075838492834251037876261039800208403973571173574643834670941676885373329688150001703134765625) := rfl
  have hBridge2 : q11EdgeS003G015082F01LogP4 = N3.frac (344165121751414923805907506732403993266718284138210641696494944788788826068592194868961) (429110314359049889916271619163742430974508695536647280519712597288271652380582354887894374500390625) := rfl
  have hBridge3 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt4 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge8 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge10 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge9.trans hBridge8
  have hInt11 : (429110314359049889916271619163742430974508695536647280519712597288271652380582354887894374500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1953040242465801563460595001766075838492834251037876261039800208403973571173574643834670941676885373329688150001703134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344165121751414923805907506732403993266718284138210641696494944788788826068592194868961 : Int) * (4307167031941138296409 : Int) * (1953040242465801563460595001766075838492834251037876261039800208403973571173574643834670941676885373329688150001703134765625 : Int) = (1482376665951702313786704567809211348627514375465179075940464104480270444028834874412166051684719106531861049 : Int) * 429110314359049889916271619163742430974508695536647280519712597288271652380582354887894374500390625 * 4551371004407114542952025 := rfl
  have hBridge15 : (q11EdgeS003G015082F01LogP4 * (q11EdgeS003G015082F01LogY ^ 2)) = N3.frac (1482376665951702313786704567809211348627514375465179075940464104480270444028834874412166051684719106531861049) (1953040242465801563460595001766075838492834251037876261039800208403973571173574643834670941676885373329688150001703134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1953040242465801563460595001766075838492834251037876261039800208403973571173574643834670941676885373329688150001703134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1953040242465801563460595001766075838492834251037876261039800208403973571173574643834670941676885373329688150001703134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1482376665951702313786704567809211348627514375465179075940464104480270444028834874412166051684719106531861049 : Int) * 1953040242465801563460595001766075838492834251037876261039800208403973571173574643834670941676885373329688150001703134765625 = (1482376665951702313786704567809211348627514375465179075940464104480270444028834874412166051684719106531861049 : Int) * 1953040242465801563460595001766075838492834251037876261039800208403973571173574643834670941676885373329688150001703134765625 := rfl
  have hBridge19 : (q11EdgeS003G015082F01LogP4 * (q11EdgeS003G015082F01LogY ^ 2)) = q11EdgeS003G015082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F01LogY ^ 2) 4 q11EdgeS003G015082F01LogP4 q11EdgeS003G015082F01LogP5 q11EdgeS003G015082F01LogP4_exact hBridge19
theorem q11EdgeS003G015082F01LogP6_exact : (q11EdgeS003G015082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082F01LogP6 := by
  have hBridge1 : q11EdgeS003G015082F01LogP6 = N3.frac (6384843904505993894298749070875661709661616807467302864031268532087081473284105894455998763291297565335989045624963810936163673041) (8889010729999089783230794878630095164826330984633471456770820104993227283254041929792975876553638809642654082279706001923136992872943126093994140625) := rfl
  have hBridge2 : q11EdgeS003G015082F01LogP5 = N3.frac (1482376665951702313786704567809211348627514375465179075940464104480270444028834874412166051684719106531861049) (1953040242465801563460595001766075838492834251037876261039800208403973571173574643834670941676885373329688150001703134765625) := rfl
  have hBridge3 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hInt4 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge8 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge10 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge9.trans hBridge8
  have hInt11 : (1953040242465801563460595001766075838492834251037876261039800208403973571173574643834670941676885373329688150001703134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8889010729999089783230794878630095164826330984633471456770820104993227283254041929792975876553638809642654082279706001923136992872943126093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1482376665951702313786704567809211348627514375465179075940464104480270444028834874412166051684719106531861049 : Int) * (4307167031941138296409 : Int) * (8889010729999089783230794878630095164826330984633471456770820104993227283254041929792975876553638809642654082279706001923136992872943126093994140625 : Int) = (6384843904505993894298749070875661709661616807467302864031268532087081473284105894455998763291297565335989045624963810936163673041 : Int) * 1953040242465801563460595001766075838492834251037876261039800208403973571173574643834670941676885373329688150001703134765625 * 4551371004407114542952025 := rfl
  have hBridge15 : (q11EdgeS003G015082F01LogP5 * (q11EdgeS003G015082F01LogY ^ 2)) = N3.frac (6384843904505993894298749070875661709661616807467302864031268532087081473284105894455998763291297565335989045624963810936163673041) (8889010729999089783230794878630095164826330984633471456770820104993227283254041929792975876553638809642654082279706001923136992872943126093994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8889010729999089783230794878630095164826330984633471456770820104993227283254041929792975876553638809642654082279706001923136992872943126093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8889010729999089783230794878630095164826330984633471456770820104993227283254041929792975876553638809642654082279706001923136992872943126093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6384843904505993894298749070875661709661616807467302864031268532087081473284105894455998763291297565335989045624963810936163673041 : Int) * 8889010729999089783230794878630095164826330984633471456770820104993227283254041929792975876553638809642654082279706001923136992872943126093994140625 = (6384843904505993894298749070875661709661616807467302864031268532087081473284105894455998763291297565335989045624963810936163673041 : Int) * 8889010729999089783230794878630095164826330984633471456770820104993227283254041929792975876553638809642654082279706001923136992872943126093994140625 := rfl
  have hBridge19 : (q11EdgeS003G015082F01LogP5 * (q11EdgeS003G015082F01LogY ^ 2)) = q11EdgeS003G015082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F01LogY ^ 2) 5 q11EdgeS003G015082F01LogP5 q11EdgeS003G015082F01LogP6 q11EdgeS003G015082F01LogP5_exact hBridge19
def q11EdgeS003G015082F01LogPositive : QI := ⟨((2980824250091 : Rat) / 1099511627776), ((2980824250093 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082F01LogPositive_exact : logPos q11EdgeS003G015082F01LogArgument q11EdgeS003G015082F01LogK = q11EdgeS003G015082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082F01LogArgument q11EdgeS003G015082F01LogK q11EdgeS003G015082F01LogDown q11EdgeS003G015082F01LogUp q11EdgeS003G015082F01LogY q11EdgeS003G015082F01LogH0 q11EdgeS003G015082F01LogP6 q11EdgeS003G015082F01LogPositive
    q11EdgeS003G015082F01LogDown_exact q11EdgeS003G015082F01LogUp_exact q11EdgeS003G015082F01LogY_exact q11EdgeS003G015082F01LogH0_exact q11EdgeS003G015082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F01LogDown = N3.frac (1033882617179) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082F01LogUp = N3.frac (258470654295) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G015082F01LogY = N3.frac (-65629010597) (2133394244955) := rfl
  have hBridge7 : q11EdgeS003G015082F01LogH0 = N3.frac (150431564035458376775890327433822853793596674074555976670649619417338565234293612501785322387416626667067647910608335325716668) (150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125) := rfl
  have hBridge8 : q11EdgeS003G015082F01LogP6 = N3.frac (6384843904505993894298749070875661709661616807467302864031268532087081473284105894455998763291297565335989045624963810936163673041) (8889010729999089783230794878630095164826330984633471456770820104993227283254041929792975876553638809642654082279706001923136992872943126093994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1033882617179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033882617178 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2133394244955 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2133394244954 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-65629010597 : Int) * 1 < (0 : Int) * 2133394244955 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65629010596 rfl
  have hBridge16 : q11EdgeS003G015082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G015082F01LogY) = N3.frac (65629010597) (2133394244955) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-65629010597) (2133394244955))
  have hInt18 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-65629010597 : Int) * (150431564035458376775890327433822853793596674074555976670649619417338565234293612501785322387416626667067647910608335325716668 : Int) * (320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375 : Int) = (-9872674710206381893177324993264159887840737773582989360987748651614529663298231282689080604382827130986975455641179347807988650791530796 : Int) * 2133394244955 * 150384098669866720386465815135987839563948237329916472100064616047105964980365247575269662509120173746385987550131141376953125 := rfl
  have hBridge22 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogH0) = N3.frac (-9872674710206381893177324993264159887840737773582989360987748651614529663298231282689080604382827130986975455641179347807988650791530796) (320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9872674710206381893177324993264159887840737773582989360987748651614529663298231282689080604382827130986975455641179347807988650791530796 : Int) * (320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375 : Int) = (-19745349420412763786354649986528319775681475547165978721975497303229059326596462565378161208765654261973950911282358695615977301583061592 : Int) * 1 * 320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogH0)) = N3.frac (-19745349420412763786354649986528319775681475547165978721975497303229059326596462565378161208765654261973950911282358695615977301583061592) (320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8889010729999089783230794878630095164826330984633471456770820104993227283254041929792975876553638809642654082279706001923136992872943126093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18963764334723301515932916260599532738904466664665046545938127680368159945346462698262596889622679555855374979227361831092192622855201716741953987998865966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65629010597 : Int) * (6384843904505993894298749070875661709661616807467302864031268532087081473284105894455998763291297565335989045624963810936163673041 : Int) * (18963764334723301515932916260599532738904466664665046545938127680368159945346462698262596889622679555855374979227361831092192622855201716741953987998865966796875 : Int) = (419030988269014729338949900656342706412769386741424928394516572631695704536964958138922906386263462513315924940796666435670990188534232215477 : Int) * 2133394244955 * 8889010729999089783230794878630095164826330984633471456770820104993227283254041929792975876553638809642654082279706001923136992872943126093994140625 := rfl
  have hBridge32 : ((-q11EdgeS003G015082F01LogY) * q11EdgeS003G015082F01LogP6) = N3.frac (419030988269014729338949900656342706412769386741424928394516572631695704536964958138922906386263462513315924940796666435670990188534232215477) (18963764334723301515932916260599532738904466664665046545938127680368159945346462698262596889622679555855374979227361831092192622855201716741953987998865966796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2133394244955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-65629010597 : Int) * (-65629010597 : Int) * (4551371004407114542952025 : Int) = (4307167031941138296409 : Int) * 2133394244955 * 2133394244955 := rfl
  have hBridge37 : (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) = N3.frac (4307167031941138296409) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G015082F01LogY ^ 2) = (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogY) := pow_two q11EdgeS003G015082F01LogY
  have hBridge39 : (q11EdgeS003G015082F01LogY ^ 2) = N3.frac (4307167031941138296409) (4551371004407114542952025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4551371004407114542952025 - (4307167031941138296409 : Int) * 1) * (4551371004407114542952025 : Int) = (4547063837375173404655616 : Int) * 1 * 4551371004407114542952025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G015082F01LogY ^ 2)) = N3.frac (4547063837375173404655616) (4551371004407114542952025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18963764334723301515932916260599532738904466664665046545938127680368159945346462698262596889622679555855374979227361831092192622855201716741953987998865966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4551371004407114542952025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18945818071835716623052756362458682145608330905172953528570842656711085427354948666805669104537086655790464224688005375168507870161942271813114606387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4547063837375173404655616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (419030988269014729338949900656342706412769386741424928394516572631695704536964958138922906386263462513315924940796666435670990188534232215477 : Int) * 4551371004407114542952025 * (18945818071835716623052756362458682145608330905172953528570842656711085427354948666805669104537086655790464224688005375168507870161942271813114606387200000000000 : Int) = (419030988269014729338949900656342706412769386741424928394516572631695704536964958138922906386263462513315924940796666435670990188534232215477 : Int) * 18963764334723301515932916260599532738904466664665046545938127680368159945346462698262596889622679555855374979227361831092192622855201716741953987998865966796875 * (4547063837375173404655616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G015082F01LogY) * q11EdgeS003G015082F01LogP6) / ((1 : Rat) - (q11EdgeS003G015082F01LogY ^ 2))) = N3.frac (419030988269014729338949900656342706412769386741424928394516572631695704536964958138922906386263462513315924940796666435670990188534232215477) (18945818071835716623052756362458682145608330905172953528570842656711085427354948666805669104537086655790464224688005375168507870161942271813114606387200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18945818071835716623052756362458682145608330905172953528570842656711085427354948666805669104537086655790464224688005375168507870161942271813114606387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9472909035917858311526378181229341072804165452586476764285421328355542713677474333402834552268543327895232112344002687584253935080971135906557303193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (419030988269014729338949900656342706412769386741424928394516572631695704536964958138922906386263462513315924940796666435670990188534232215477 : Int) * (9472909035917858311526378181229341072804165452586476764285421328355542713677474333402834552268543327895232112344002687584253935080971135906557303193600000000000 : Int) = (419030988269014729338949900656342706412769386741424928394516572631695704536964958138922906386263462513315924940796666435670990188534232215477 : Int) * 1 * 18945818071835716623052756362458682145608330905172953528570842656711085427354948666805669104537086655790464224688005375168507870161942271813114606387200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G015082F01LogY) * q11EdgeS003G015082F01LogP6) / ((1 : Rat) - (q11EdgeS003G015082F01LogY ^ 2)))) = N3.frac (419030988269014729338949900656342706412769386741424928394516572631695704536964958138922906386263462513315924940796666435670990188534232215477) (9472909035917858311526378181229341072804165452586476764285421328355542713677474333402834552268543327895232112344002687584253935080971135906557303193600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G015082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G015082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G015082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G015082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((258470654295 : Int) * 1099511627776 - (1033882617179 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G015082F01LogUp - q11EdgeS003G015082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1033882617179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1033882617179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1033882617179 : Int) = (1 : Int) * 1099511627776 * (1033882617179 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G015082F01LogUp - q11EdgeS003G015082F01LogDown) / q11EdgeS003G015082F01LogDown) = N3.frac (1) (1033882617179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9472909035917858311526378181229341072804165452586476764285421328355542713677474333402834552268543327895232112344002687584253935080971135906557303193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (145882799153135017997506223990931852521184147969831742169995488456675357790633104734403652104935567249586574530097641388797510600246955492960982469181440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19745349420412763786354649986528319775681475547165978721975497303229059326596462565378161208765654261973950911282358695615977301583061592 : Int) * 9472909035917858311526378181229341072804165452586476764285421328355542713677474333402834552268543327895232112344002687584253935080971135906557303193600000000000 - (419030988269014729338949900656342706412769386741424928394516572631695704536964958138922906386263462513315924940796666435670990188534232215477 : Int) * 320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375) * (145882799153135017997506223990931852521184147969831742169995488456675357790633104734403652104935567249586574530097641388797510600246955492960982469181440000000000 : Int) = (-8978336430589571785885824588435166567580054827060567296979895560822920519788185342766738911510448114487713769498775985528157158595840980742679737380125143788413 : Int) * 320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375 * 9472909035917858311526378181229341072804165452586476764285421328355542713677474333402834552268543327895232112344002687584253935080971135906557303193600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082F01LogY) * q11EdgeS003G015082F01LogP6) / ((1 : Rat) - (q11EdgeS003G015082F01LogY ^ 2))))) = N3.frac (-8978336430589571785885824588435166567580054827060567296979895560822920519788185342766738911510448114487713769498775985528157158595840980742679737380125143788413) (145882799153135017997506223990931852521184147969831742169995488456675357790633104734403652104935567249586574530097641388797510600246955492960982469181440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G015082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (145882799153135017997506223990931852521184147969831742169995488456675357790633104734403652104935567249586574530097641388797510600246955492960982469181440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7123183552399170800659483593307219361385944725089440535644310959798601454620757067109553325436306994608719459477423895937378447277683373679735472128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8978336430589571785885824588435166567580054827060567296979895560822920519788185342766738911510448114487713769498775985528157158595840980742679737380125143788413 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 145882799153135017997506223990931852521184147969831742169995488456675357790633104734403652104935567249586574530097641388797510600246955492960982469181440000000000) * (7123183552399170800659483593307219361385944725089440535644310959798601454620757067109553325436306994608719459477423895937378447277683373679735472128000000000000000000000 : Int) = (19311263050300961337533102199774502701626037789328500901870591171302272870212588992734392782263390834961392854578218241699002726680557017375071055530426924337150554201879 : Int) * 145882799153135017997506223990931852521184147969831742169995488456675357790633104734403652104935567249586574530097641388797510600246955492960982469181440000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082F01LogY) * q11EdgeS003G015082F01LogP6) / ((1 : Rat) - (q11EdgeS003G015082F01LogY ^ 2))))) + ((q11EdgeS003G015082F01LogK : Rat) * L2.lo)) = N3.frac (19311263050300961337533102199774502701626037789328500901870591171302272870212588992734392782263390834961392854578218241699002726680557017375071055530426924337150554201879) (7123183552399170800659483593307219361385944725089440535644310959798601454620757067109553325436306994608719459477423895937378447277683373679735472128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9472909035917858311526378181229341072804165452586476764285421328355542713677474333402834552268543327895232112344002687584253935080971135906557303193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (243137998588558363329177039984886420868640246616386236949992480761125596317721841224006086841559278749310957550162735647995851000411592488268304115302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19745349420412763786354649986528319775681475547165978721975497303229059326596462565378161208765654261973950911282358695615977301583061592 : Int) * 9472909035917858311526378181229341072804165452586476764285421328355542713677474333402834552268543327895232112344002687584253935080971135906557303193600000000000 + (419030988269014729338949900656342706412769386741424928394516572631695704536964958138922906386263462513315924940796666435670990188534232215477 : Int) * 320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375) * (243137998588558363329177039984886420868640246616386236949992480761125596317721841224006086841559278749310957550162735647995851000411592488268304115302400000000000 : Int) = (-14963894050982619621632783582915854839900663144742019899110997415311721208728458176184185352953212339681480421336435566863377784032172757540022065955451319252869 : Int) * 320828570635038531749366343482959387634591026217160297229134674758527606872162988750964066179162103871029547569504056569117271147802734375 * 9472909035917858311526378181229341072804165452586476764285421328355542713677474333402834552268543327895232112344002687584253935080971135906557303193600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F01LogY) * q11EdgeS003G015082F01LogP6) / ((1 : Rat) - (q11EdgeS003G015082F01LogY ^ 2))))) = N3.frac (-14963894050982619621632783582915854839900663144742019899110997415311721208728458176184185352953212339681480421336435566863377784032172757540022065955451319252869) (243137998588558363329177039984886420868640246616386236949992480761125596317721841224006086841559278749310957550162735647995851000411592488268304115302400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (243137998588558363329177039984886420868640246616386236949992480761125596317721841224006086841559278749310957550162735647995851000411592488268304115302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1033882617179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (243137998588558363329177039984886420868640246616386236949992480761125596317721841224006086841559278749310957550162735647995851000411592488268304115302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14963894050982619621632783582915854839900663144742019899110997415311721208728458176184185352953212339681480421336435566863377784032172757540022065955451319252869 : Int) * 1033882617179 + (1 : Int) * 243137998588558363329177039984886420868640246616386236949992480761125596317721841224006086841559278749310957550162735647995851000411592488268304115302400000000000) * (243137998588558363329177039984886420868640246616386236949992480761125596317721841224006086841559278749310957550162735647995851000411592488268304115302400000000000 : Int) = (-14963894050747449792342131176206370276447664607664813668764282608597903976264676157004821531817509888018857545550429907785285630875275879772584903049851319252869 : Int) * 243137998588558363329177039984886420868640246616386236949992480761125596317721841224006086841559278749310957550162735647995851000411592488268304115302400000000000 * 1033882617179 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F01LogY) * q11EdgeS003G015082F01LogP6) / ((1 : Rat) - (q11EdgeS003G015082F01LogY ^ 2))))) + ((q11EdgeS003G015082F01LogUp - q11EdgeS003G015082F01LogDown) / q11EdgeS003G015082F01LogDown)) = N3.frac (-14963894050747449792342131176206370276447664607664813668764282608597903976264676157004821531817509888018857545550429907785285630875275879772584903049851319252869) (243137998588558363329177039984886420868640246616386236949992480761125596317721841224006086841559278749310957550162735647995851000411592488268304115302400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G015082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (243137998588558363329177039984886420868640246616386236949992480761125596317721841224006086841559278749310957550162735647995851000411592488268304115302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2374394517466390266886494531102406453795314908363146845214770319932867151540252355703184441812102331536239819825807965312459482425894457893245157376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14963894050747449792342131176206370276447664607664813668764282608597903976264676157004821531817509888018857545550429907785285630875275879772584903049851319252869 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 243137998588558363329177039984886420868640246616386236949992480761125596317721841224006086841559278749310957550162735647995851000411592488268304115302400000000000) * (2374394517466390266886494531102406453795314908363146845214770319932867151540252355703184441812102331536239819825807965312459482425894457893245157376000000000000000000000 : Int) = (6437087683435950359761425946137788082731164304750538817970634273694890193435273179908706243560167950856499666542157713213719204436993387602144760013254322666558901040547 : Int) * 243137998588558363329177039984886420868640246616386236949992480761125596317721841224006086841559278749310957550162735647995851000411592488268304115302400000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F01LogY) * q11EdgeS003G015082F01LogP6) / ((1 : Rat) - (q11EdgeS003G015082F01LogY ^ 2))))) + ((q11EdgeS003G015082F01LogUp - q11EdgeS003G015082F01LogDown) / q11EdgeS003G015082F01LogDown)) + ((q11EdgeS003G015082F01LogK : Rat) * L2.hi)) = N3.frac (6437087683435950359761425946137788082731164304750538817970634273694890193435273179908706243560167950856499666542157713213719204436993387602144760013254322666558901040547) (2374394517466390266886494531102406453795314908363146845214770319932867151540252355703184441812102331536239819825807965312459482425894457893245157376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7123183552399170800659483593307219361385944725089440535644310959798601454620757067109553325436306994608719459477423895937378447277683373679735472128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2980824250091 : Int) * 7123183552399170800659483593307219361385944725089440535644310959798601454620757067109553325436306994608719459477423895937378447277683373679735472128000000000000000000000 ≤ (19311263050300961337533102199774502701626037789328500901870591171302272870212588992734392782263390834961392854578218241699002726680557017375071055530426924337150554201879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6129261162634133689719626126059844177559851040927169809897871895467355199129593009711325932686664886921045492187356245435148555807475080724762710509595680088495807791104 rfl
  have hInt115 : (19311263050300961337533102199774502701626037789328500901870591171302272870212588992734392782263390834961392854578218241699002726680557017375071055530426924337150554201879 : Int) * 1099511627776 < ((2980824250091 : Int)+1) * 7123183552399170800659483593307219361385944725089440535644310959798601454620757067109553325436306994608719459477423895937378447277683373679735472128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993922389765037110939857467247375183826093684162270725746439064331246255491164057398227392749642107687673967290067650502229891470208292954972761618404319911504192208895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082F01LogY) * q11EdgeS003G015082F01LogP6) / ((1 : Rat) - (q11EdgeS003G015082F01LogY ^ 2))))) + ((q11EdgeS003G015082F01LogK : Rat) * L2.lo))) = N3.frac (2980824250091) 1099511627776 := root129_rdn_cert (2980824250091 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2374394517466390266886494531102406453795314908363146845214770319932867151540252355703184441812102331536239819825807965312459482425894457893245157376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2980824250093 : Int)-1) * 2374394517466390266886494531102406453795314908363146845214770319932867151540252355703184441812102331536239819825807965312459482425894457893245157376000000000000000000000 < (6437087683435950359761425946137788082731164304750538817970634273694890193435273179908706243560167950856499666542157713213719204436993387602144760013254322666558901040547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2193809592675452696850387536876011535407371263373713641536567784163872395276097830133039070699498495635810312417801479209020821811316123336413171584510163673532147433471 rfl
  have hInt119 : (6437087683435950359761425946137788082731164304750538817970634273694890193435273179908706243560167950856499666542157713213719204436993387602144760013254322666558901040547 : Int) * 1099511627776 ≤ (2980824250093 : Int) * 2374394517466390266886494531102406453795314908363146845214770319932867151540252355703184441812102331536239819825807965312459482425894457893245157376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180584924790937570036106994226394918387943644989433203678202535768994756264154525570145371112603835900429507408006486103438660614578334556831985791489836326467852566528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F01LogY) * q11EdgeS003G015082F01LogP6) / ((1 : Rat) - (q11EdgeS003G015082F01LogY ^ 2))))) + ((q11EdgeS003G015082F01LogUp - q11EdgeS003G015082F01LogDown) / q11EdgeS003G015082F01LogDown)) + ((q11EdgeS003G015082F01LogK : Rat) * L2.hi))) = N3.frac (2980824250093) 1099511627776 := root129_rup_cert (2980824250093 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G015082F01LogPositive.lo = N3.frac (2980824250091) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G015082F01LogPositive.hi = N3.frac (2980824250093) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2980824250091 : Int) * 1099511627776 = (2980824250091 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082F01LogY) * q11EdgeS003G015082F01LogP6) / ((1 : Rat) - (q11EdgeS003G015082F01LogY ^ 2))))) + ((q11EdgeS003G015082F01LogK : Rat) * L2.lo))) = q11EdgeS003G015082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2980824250093 : Int) * 1099511627776 = (2980824250093 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G015082F01LogY * q11EdgeS003G015082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F01LogY) * q11EdgeS003G015082F01LogP6) / ((1 : Rat) - (q11EdgeS003G015082F01LogY ^ 2))))) + ((q11EdgeS003G015082F01LogUp - q11EdgeS003G015082F01LogDown) / q11EdgeS003G015082F01LogDown)) + ((q11EdgeS003G015082F01LogK : Rat) * L2.hi))) = q11EdgeS003G015082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G015082F01LogValue : QI := ⟨((2980824250091 : Rat) / 1099511627776), ((2980824250093 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082F01LogValue_exact : logI q11EdgeS003G015082F01LogArgument = q11EdgeS003G015082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082F01LogArgument q11EdgeS003G015082F01LogK q11EdgeS003G015082F01LogPositive q11EdgeS003G015082F01LogValue q11EdgeS003G015082F01LogK_exact q11EdgeS003G015082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F01LogArgument = N3.frac (387363379302134654086473488001219311396763161) (25747031906735761170500941393434354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt7 : (0 : Int) * 25747031906735761170500941393434354025000000 < (387363379302134654086473488001219311396763161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387363379302134654086473488001219311396763160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082F01LogPositive.lo = N3.frac (2980824250091) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G015082F01LogPositive.hi = N3.frac (2980824250093) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G015082F01LogValue.lo = N3.frac (2980824250091) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G015082F01LogValue.hi = N3.frac (2980824250093) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2980824250091 : Int) * 1099511627776 = (2980824250091 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G015082F01LogPositive.lo = q11EdgeS003G015082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2980824250093 : Int) * 1099511627776 = (2980824250093 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G015082F01LogPositive.hi = q11EdgeS003G015082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082F01AtanMagnitude : Rat := ((19632092150254481989381 : Rat) / 1394394888850000000000)
def q11EdgeS003G015082F01AtanReduced : Rat := ((1394394888850000000000 : Rat) / 19632092150254481989381)
def q11EdgeS003G015082F01AtanRatio : Rat := ((1394394888850000000000 : Rat) / 19632092150254481989381)
def q11EdgeS003G015082F01AtanDown : Rat := ((610111281 : Rat) / 8589934592)
def q11EdgeS003G015082F01AtanUp : Rat := ((78094243969 : Rat) / 1099511627776)
def q11EdgeS003G015082F01AtanIndex : Nat := 0
theorem q11EdgeS003G015082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082F01AtanArgument = q11EdgeS003G015082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082F01AtanArgument = N3.frac (19632092150254481989381) (1394394888850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (0 : Int) * 1394394888850000000000 ≤ (19632092150254481989381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19632092150254481989381 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082F01AtanMagnitude = N3.frac (19632092150254481989381) (1394394888850000000000) := rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19632092150254481989381 : Int) * 1394394888850000000000 = (19632092150254481989381 : Int) * 1394394888850000000000 := rfl
  have hBridge11 : q11EdgeS003G015082F01AtanArgument = q11EdgeS003G015082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082F01AtanMagnitude = q11EdgeS003G015082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G015082F01AtanMagnitude = N3.frac (19632092150254481989381) (1394394888850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (1 : Int) * 1394394888850000000000 < (19632092150254481989381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18237697261404481989380 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19632092150254481989381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19632092150254481989381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1394394888850000000000 * (19632092150254481989381 : Int) = (1394394888850000000000 : Int) * 1 * (19632092150254481989381 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082F01AtanMagnitude) = N3.frac (1394394888850000000000) (19632092150254481989381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082F01AtanReduced = N3.frac (1394394888850000000000) (19632092150254481989381) := rfl
  have hInt14 : (19632092150254481989381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19632092150254481989381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1394394888850000000000 : Int) * 19632092150254481989381 = (1394394888850000000000 : Int) * 19632092150254481989381 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082F01AtanMagnitude) = q11EdgeS003G015082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082F01AtanIndex_exact : atIdx q11EdgeS003G015082F01AtanReduced = q11EdgeS003G015082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G015082F01AtanReduced = N3.frac (1394394888850000000000) (19632092150254481989381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19632092150254481989381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19632092150254481989380 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1394394888850000000000 : Int) * 8 < (1 : Int) * 19632092150254481989381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8476933039454481989380 rfl
  have hBridge13 : q11EdgeS003G015082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G015082F01AtanIndex]
theorem q11EdgeS003G015082F01AtanRatio_exact : (q11EdgeS003G015082F01AtanReduced - (q11EdgeS003G015082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082F01AtanReduced * ((q11EdgeS003G015082F01AtanIndex : Rat) / 4)) = q11EdgeS003G015082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G015082F01AtanReduced = N3.frac (1394394888850000000000) (19632092150254481989381) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G015082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G015082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G015082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19632092150254481989381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19632092150254481989381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1394394888850000000000 : Int) * 1 - (0 : Int) * 19632092150254481989381) * (19632092150254481989381 : Int) = (1394394888850000000000 : Int) * 19632092150254481989381 * 1 := rfl
  have hBridge16 : (q11EdgeS003G015082F01AtanReduced - ((q11EdgeS003G015082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1394394888850000000000) (19632092150254481989381) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19632092150254481989381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394394888850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19632092150254481989381 * 1 := rfl
  have hBridge22 : (q11EdgeS003G015082F01AtanReduced * ((q11EdgeS003G015082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082F01AtanReduced * ((q11EdgeS003G015082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19632092150254481989381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19632092150254481989381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1394394888850000000000 : Int) * 1 * (19632092150254481989381 : Int) = (1394394888850000000000 : Int) * 19632092150254481989381 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082F01AtanReduced - ((q11EdgeS003G015082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082F01AtanReduced * ((q11EdgeS003G015082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1394394888850000000000) (19632092150254481989381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082F01AtanRatio = N3.frac (1394394888850000000000) (19632092150254481989381) := rfl
  have hInt35 : (19632092150254481989381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19632092150254481989381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1394394888850000000000 : Int) * 19632092150254481989381 = (1394394888850000000000 : Int) * 19632092150254481989381 := rfl
  have hBridge38 : ((q11EdgeS003G015082F01AtanReduced - ((q11EdgeS003G015082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082F01AtanReduced * ((q11EdgeS003G015082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082F01AtanDown_exact : rdn q11EdgeS003G015082F01AtanRatio = q11EdgeS003G015082F01AtanDown := by
  have hBridge1 : q11EdgeS003G015082F01AtanRatio = N3.frac (1394394888850000000000) (19632092150254481989381) := rfl
  have hInt2 : 0 < (19632092150254481989381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78094243968 : Int) * 19632092150254481989381 ≤ (1394394888850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17766862933418200696192 rfl
  have hInt4 : (1394394888850000000000 : Int) * 1099511627776 < ((78094243968 : Int)+1) * 19632092150254481989381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865229216836281293188 rfl
  have hBridge5 : (rdn q11EdgeS003G015082F01AtanRatio) = N3.frac (78094243968) 1099511627776 := root129_rdn_cert (78094243968 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78094243968 : Int) * 8589934592 = (610111281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082F01AtanRatio) = q11EdgeS003G015082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082F01AtanUp_exact : rup q11EdgeS003G015082F01AtanRatio = q11EdgeS003G015082F01AtanUp := by
  have hBridge1 : q11EdgeS003G015082F01AtanRatio = N3.frac (1394394888850000000000) (19632092150254481989381) := rfl
  have hInt2 : 0 < (19632092150254481989381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78094243969 : Int)-1) * 19632092150254481989381 < (1394394888850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17766862933418200696191 rfl
  have hInt4 : (1394394888850000000000 : Int) * 1099511627776 ≤ (78094243969 : Int) * 19632092150254481989381 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1865229216836281293189 rfl
  have hBridge5 : (rup q11EdgeS003G015082F01AtanRatio) = N3.frac (78094243969) 1099511627776 := root129_rup_cert (78094243969 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082F01AtanUp = N3.frac (78094243969) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78094243969 : Int) * 1099511627776 = (78094243969 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082F01AtanRatio) = q11EdgeS003G015082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082F01AtanH0 : Rat := ((840679756797833008986028342902896095189888879829008085453513734662018031672323906438986429978908753213 : Rat) / (385 * 2 ^ 330))
def q11EdgeS003G015082F01AtanH1 : Rat := ((11378048573017349004630882440060466035837973598525432335393431143317692247073042921 : Rat) / (1155 * 2 ^ 264))
def q11EdgeS003G015082F01AtanH2 : Rat := ((30822527463694816492438717076565670732302758271680520688612733 : Rat) / (385 * 2 ^ 198))
def q11EdgeS003G015082F01AtanH3 : Rat := ((59655678302311648342547042145729262232391 : Rat) / (77 * 2 ^ 132))
def q11EdgeS003G015082F01AtanH4 : Rat := ((808306617266389122455 : Rat) / (99 * 2 ^ 66))
def q11EdgeS003G015082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082F01AtanP1 : Rat := ((372235775203460961 : Rat) / (1 * 2 ^ 66))
def q11EdgeS003G015082F01AtanP2 : Rat := ((138559472341321522041555912651043521 : Rat) / (1 * 2 ^ 132))
def q11EdgeS003G015082F01AtanP3 : Rat := ((51576792598754324679536344236051137521377147435483681 : Rat) / (1 * 2 ^ 198))
def q11EdgeS003G015082F01AtanP4 : Rat := ((19198727375505443869129080039577759747595176828179082957549970236077441 : Rat) / (1 * 2 ^ 264))
def q11EdgeS003G015082F01AtanP5 : Rat := ((7146453167541176437141607153913818930308304065372114899919153370695058360405488016280801 : Rat) / (1 * 2 ^ 330))
def q11EdgeS003G015082F01AtanP6 : Rat := ((2660165534774918884700566688654042157352763063449959424581270812424507104563771957952681519322250417309761 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS003G015082F01AtanH6_exact : hsum (-q11EdgeS003G015082F01AtanDown ^ 2) 6 0 = q11EdgeS003G015082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge8 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (-372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082F01AtanH5_exact : hsum (-q11EdgeS003G015082F01AtanDown ^ 2) 5 1 = q11EdgeS003G015082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge8 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (-372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-372235775203460961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH6)) = q11EdgeS003G015082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F01AtanDown ^ 2) 5 0 q11EdgeS003G015082F01AtanH6 q11EdgeS003G015082F01AtanH5 q11EdgeS003G015082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8afd29863524f08c : q11EdgeS003G015082F01AtanH4 = N3.frac (808306617266389122455) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanH4_exact : hsum (-q11EdgeS003G015082F01AtanDown ^ 2) 4 2 = q11EdgeS003G015082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge8 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (-372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F01AtanH4 = N3.frac (808306617266389122455) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_8afd29863524f08c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-372235775203460961 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-372235775203460961 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH5) = N3.frac (-372235775203460961) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-372235775203460961 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (808306617266389122455 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH5)) = N3.frac (808306617266389122455) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (808306617266389122455 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (808306617266389122455 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH5)) = q11EdgeS003G015082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F01AtanDown ^ 2) 4 1 q11EdgeS003G015082F01AtanH5 q11EdgeS003G015082F01AtanH4 q11EdgeS003G015082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7d4278004d221bfd : q11EdgeS003G015082F01AtanH3 = N3.frac (59655678302311648342547042145729262232391) (((77 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanH3_exact : hsum (-q11EdgeS003G015082F01AtanDown ^ 2) 3 3 = q11EdgeS003G015082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge8 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (-372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F01AtanH3 = N3.frac (59655678302311648342547042145729262232391) (((77 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_7d4278004d221bfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F01AtanH4 = N3.frac (808306617266389122455) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_8afd29863524f08c
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-372235775203460961 : Int) * (808306617266389122455 : Int) * (((11 * 2 ^ 132 : Nat) : Int) : Int) = (-33431182253360175286698394608848997695 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH4) = N3.frac (-33431182253360175286698394608848997695) (((11 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 132 : Nat) : Int) + (-33431182253360175286698394608848997695 : Int) * 7) * (((77 * 2 ^ 132 : Nat) : Int) : Int) = (59655678302311648342547042145729262232391 : Int) * 7 * ((11 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH4)) = N3.frac (59655678302311648342547042145729262232391) (((77 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (59655678302311648342547042145729262232391 : Int) * ((77 * 2 ^ 132 : Nat) : Int) = (59655678302311648342547042145729262232391 : Int) * ((77 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH4)) = q11EdgeS003G015082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F01AtanDown ^ 2) 3 2 q11EdgeS003G015082F01AtanH4 q11EdgeS003G015082F01AtanH3 q11EdgeS003G015082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_db7ac0ff806c35b9 : q11EdgeS003G015082F01AtanH2 = N3.frac (30822527463694816492438717076565670732302758271680520688612733) (((385 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanH2_exact : hsum (-q11EdgeS003G015082F01AtanDown ^ 2) 2 4 = q11EdgeS003G015082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge8 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (-372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F01AtanH2 = N3.frac (30822527463694816492438717076565670732302758271680520688612733) (((385 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_db7ac0ff806c35b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F01AtanH3 = N3.frac (59655678302311648342547042145729262232391) (((77 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_7d4278004d221bfd
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-372235775203460961 : Int) * (59655678302311648342547042145729262232391 : Int) * (((77 * 2 ^ 198 : Nat) : Int) : Int) = (-22205977658149262348810640200341873249929871727648278187751 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((77 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH3) = N3.frac (-22205977658149262348810640200341873249929871727648278187751) (((77 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 198 : Nat) : Int) + (-22205977658149262348810640200341873249929871727648278187751 : Int) * 5) * (((385 * 2 ^ 198 : Nat) : Int) : Int) = (30822527463694816492438717076565670732302758271680520688612733 : Int) * 5 * ((77 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH3)) = N3.frac (30822527463694816492438717076565670732302758271680520688612733) (((385 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (30822527463694816492438717076565670732302758271680520688612733 : Int) * ((385 * 2 ^ 198 : Nat) : Int) = (30822527463694816492438717076565670732302758271680520688612733 : Int) * ((385 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH3)) = q11EdgeS003G015082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F01AtanDown ^ 2) 2 3 q11EdgeS003G015082F01AtanH3 q11EdgeS003G015082F01AtanH2 q11EdgeS003G015082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d1f4e2cb575d7349 : q11EdgeS003G015082F01AtanH1 = N3.frac (11378048573017349004630882440060466035837973598525432335393431143317692247073042921) (((1155 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanH1_exact : hsum (-q11EdgeS003G015082F01AtanDown ^ 2) 1 5 = q11EdgeS003G015082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge8 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (-372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F01AtanH1 = N3.frac (11378048573017349004630882440060466035837973598525432335393431143317692247073042921) (((1155 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_d1f4e2cb575d7349
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F01AtanH2 = N3.frac (30822527463694816492438717076565670732302758271680520688612733) (((385 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_db7ac0ff806c35b9
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-372235775203460961 : Int) * (30822527463694816492438717076565670732302758271680520688612733 : Int) * (((385 * 2 ^ 264 : Nat) : Int) : Int) = (-11473247404178405438757947465271387393438696706700552111836112167408603413016413 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((385 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH2) = N3.frac (-11473247404178405438757947465271387393438696706700552111836112167408603413016413) (((385 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 264 : Nat) : Int) + (-11473247404178405438757947465271387393438696706700552111836112167408603413016413 : Int) * 3) * (((1155 * 2 ^ 264 : Nat) : Int) : Int) = (11378048573017349004630882440060466035837973598525432335393431143317692247073042921 : Int) * 3 * ((385 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH2)) = N3.frac (11378048573017349004630882440060466035837973598525432335393431143317692247073042921) (((1155 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (11378048573017349004630882440060466035837973598525432335393431143317692247073042921 : Int) * ((1155 * 2 ^ 264 : Nat) : Int) = (11378048573017349004630882440060466035837973598525432335393431143317692247073042921 : Int) * ((1155 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH2)) = q11EdgeS003G015082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F01AtanDown ^ 2) 1 4 q11EdgeS003G015082F01AtanH2 q11EdgeS003G015082F01AtanH1 q11EdgeS003G015082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_61cd075aff9d49dc : q11EdgeS003G015082F01AtanH0 = N3.frac (840679756797833008986028342902896095189888879829008085453513734662018031672323906438986429978908753213) (((385 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanH0_exact : hsum (-q11EdgeS003G015082F01AtanDown ^ 2) 0 6 = q11EdgeS003G015082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge8 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (-372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F01AtanH0 = N3.frac (840679756797833008986028342902896095189888879829008085453513734662018031672323906438986429978908753213) (((385 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_61cd075aff9d49dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F01AtanH1 = N3.frac (11378048573017349004630882440060466035837973598525432335393431143317692247073042921) (((1155 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_d1f4e2cb575d7349
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-372235775203460961 : Int) * (11378048573017349004630882440060466035837973598525432335393431143317692247073042921 : Int) * (((385 * 2 ^ 330 : Nat) : Int) : Int) = (-1411772243626581897385014537388130471081351064878702570407948805813873019435824002066143174966969027 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1155 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH1) = N3.frac (-1411772243626581897385014537388130471081351064878702570407948805813873019435824002066143174966969027) (((385 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 330 : Nat) : Int) + (-1411772243626581897385014537388130471081351064878702570407948805813873019435824002066143174966969027 : Int) * 1) * (((385 * 2 ^ 330 : Nat) : Int) : Int) = (840679756797833008986028342902896095189888879829008085453513734662018031672323906438986429978908753213 : Int) * 1 * ((385 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH1)) = N3.frac (840679756797833008986028342902896095189888879829008085453513734662018031672323906438986429978908753213) (((385 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (840679756797833008986028342902896095189888879829008085453513734662018031672323906438986429978908753213 : Int) * ((385 * 2 ^ 330 : Nat) : Int) = (840679756797833008986028342902896095189888879829008085453513734662018031672323906438986429978908753213 : Int) * ((385 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082F01AtanDown ^ 2)) * q11EdgeS003G015082F01AtanH1)) = q11EdgeS003G015082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F01AtanDown ^ 2) 0 5 q11EdgeS003G015082F01AtanH1 q11EdgeS003G015082F01AtanH0 q11EdgeS003G015082F01AtanH1_exact hBridge33
theorem q11EdgeS003G015082F01AtanP0_exact : (q11EdgeS003G015082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G015082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_47d3570e1f70725d : q11EdgeS003G015082F01AtanP1 = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanP1_exact : (q11EdgeS003G015082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G015082F01AtanP1 = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_47d3570e1f70725d
  have hBridge2 : q11EdgeS003G015082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge10 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (372235775203460961 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F01AtanP0 * (q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (372235775203460961 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (372235775203460961 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F01AtanP0 * (q11EdgeS003G015082F01AtanDown ^ 2)) = q11EdgeS003G015082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F01AtanDown ^ 2) 0 q11EdgeS003G015082F01AtanP0 q11EdgeS003G015082F01AtanP1 q11EdgeS003G015082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_91833e4699643a38 : q11EdgeS003G015082F01AtanP2 = N3.frac (138559472341321522041555912651043521) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanP2_exact : (q11EdgeS003G015082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G015082F01AtanP2 = N3.frac (138559472341321522041555912651043521) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_91833e4699643a38
  have hBridge2 : q11EdgeS003G015082F01AtanP1 = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_47d3570e1f70725d
  have hBridge3 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge10 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (372235775203460961 : Int) * (372235775203460961 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (138559472341321522041555912651043521 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F01AtanP1 * (q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (138559472341321522041555912651043521) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138559472341321522041555912651043521 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (138559472341321522041555912651043521 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F01AtanP1 * (q11EdgeS003G015082F01AtanDown ^ 2)) = q11EdgeS003G015082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F01AtanDown ^ 2) 1 q11EdgeS003G015082F01AtanP1 q11EdgeS003G015082F01AtanP2 q11EdgeS003G015082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7ecf95a775f0eae7 : q11EdgeS003G015082F01AtanP3 = N3.frac (51576792598754324679536344236051137521377147435483681) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanP3_exact : (q11EdgeS003G015082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G015082F01AtanP3 = N3.frac (51576792598754324679536344236051137521377147435483681) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_7ecf95a775f0eae7
  have hBridge2 : q11EdgeS003G015082F01AtanP2 = N3.frac (138559472341321522041555912651043521) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_91833e4699643a38
  have hBridge3 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge10 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138559472341321522041555912651043521 : Int) * (372235775203460961 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (51576792598754324679536344236051137521377147435483681 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F01AtanP2 * (q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (51576792598754324679536344236051137521377147435483681) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51576792598754324679536344236051137521377147435483681 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (51576792598754324679536344236051137521377147435483681 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F01AtanP2 * (q11EdgeS003G015082F01AtanDown ^ 2)) = q11EdgeS003G015082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F01AtanDown ^ 2) 2 q11EdgeS003G015082F01AtanP2 q11EdgeS003G015082F01AtanP3 q11EdgeS003G015082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_835d1b02100cf916 : q11EdgeS003G015082F01AtanP4 = N3.frac (19198727375505443869129080039577759747595176828179082957549970236077441) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanP4_exact : (q11EdgeS003G015082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G015082F01AtanP4 = N3.frac (19198727375505443869129080039577759747595176828179082957549970236077441) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_835d1b02100cf916
  have hBridge2 : q11EdgeS003G015082F01AtanP3 = N3.frac (51576792598754324679536344236051137521377147435483681) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_7ecf95a775f0eae7
  have hBridge3 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge10 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51576792598754324679536344236051137521377147435483681 : Int) * (372235775203460961 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (19198727375505443869129080039577759747595176828179082957549970236077441 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F01AtanP3 * (q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (19198727375505443869129080039577759747595176828179082957549970236077441) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19198727375505443869129080039577759747595176828179082957549970236077441 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (19198727375505443869129080039577759747595176828179082957549970236077441 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F01AtanP3 * (q11EdgeS003G015082F01AtanDown ^ 2)) = q11EdgeS003G015082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F01AtanDown ^ 2) 3 q11EdgeS003G015082F01AtanP3 q11EdgeS003G015082F01AtanP4 q11EdgeS003G015082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2292cdce65e92650 : q11EdgeS003G015082F01AtanP5 = N3.frac (7146453167541176437141607153913818930308304065372114899919153370695058360405488016280801) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanP5_exact : (q11EdgeS003G015082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G015082F01AtanP5 = N3.frac (7146453167541176437141607153913818930308304065372114899919153370695058360405488016280801) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_2292cdce65e92650
  have hBridge2 : q11EdgeS003G015082F01AtanP4 = N3.frac (19198727375505443869129080039577759747595176828179082957549970236077441) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_835d1b02100cf916
  have hBridge3 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge10 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19198727375505443869129080039577759747595176828179082957549970236077441 : Int) * (372235775203460961 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (7146453167541176437141607153913818930308304065372114899919153370695058360405488016280801 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F01AtanP4 * (q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (7146453167541176437141607153913818930308304065372114899919153370695058360405488016280801) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7146453167541176437141607153913818930308304065372114899919153370695058360405488016280801 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (7146453167541176437141607153913818930308304065372114899919153370695058360405488016280801 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F01AtanP4 * (q11EdgeS003G015082F01AtanDown ^ 2)) = q11EdgeS003G015082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F01AtanDown ^ 2) 4 q11EdgeS003G015082F01AtanP4 q11EdgeS003G015082F01AtanP5 q11EdgeS003G015082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ec1a234ed0e0405 : q11EdgeS003G015082F01AtanP6 = N3.frac (2660165534774918884700566688654042157352763063449959424581270812424507104563771957952681519322250417309761) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanP6_exact : (q11EdgeS003G015082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G015082F01AtanP6 = N3.frac (2660165534774918884700566688654042157352763063449959424581270812424507104563771957952681519322250417309761) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_9ec1a234ed0e0405
  have hBridge2 : q11EdgeS003G015082F01AtanP5 = N3.frac (7146453167541176437141607153913818930308304065372114899919153370695058360405488016280801) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_2292cdce65e92650
  have hBridge3 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (610111281 : Int) * (610111281 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (372235775203460961 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F01AtanDown ^ 2) = (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanDown) := pow_two q11EdgeS003G015082F01AtanDown
  have hBridge10 : (q11EdgeS003G015082F01AtanDown ^ 2) = N3.frac (372235775203460961) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7146453167541176437141607153913818930308304065372114899919153370695058360405488016280801 : Int) * (372235775203460961 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (2660165534774918884700566688654042157352763063449959424581270812424507104563771957952681519322250417309761 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F01AtanP5 * (q11EdgeS003G015082F01AtanDown ^ 2)) = N3.frac (2660165534774918884700566688654042157352763063449959424581270812424507104563771957952681519322250417309761) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2660165534774918884700566688654042157352763063449959424581270812424507104563771957952681519322250417309761 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (2660165534774918884700566688654042157352763063449959424581270812424507104563771957952681519322250417309761 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F01AtanP5 * (q11EdgeS003G015082F01AtanDown ^ 2)) = q11EdgeS003G015082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F01AtanDown ^ 2) 5 q11EdgeS003G015082F01AtanP5 q11EdgeS003G015082F01AtanP6 q11EdgeS003G015082F01AtanP5_exact hBridge19
def q11EdgeS003G015082F01AtanSeries : QI := ⟨((37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347 : Rat) / (385 * 2 ^ 429)), ((37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357 : Rat) / (385 * 2 ^ 429))⟩
def q11EdgeS003G015082F01AtanShifted : QI := ⟨((37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347 : Rat) / (385 * 2 ^ 429)), ((37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357 : Rat) / (385 * 2 ^ 429))⟩
def q11EdgeS003G015082F01AtanPositive : QI := ⟨((15269263905810772665865558261141357784904609300917440406507093601707043318300308921741188858636649204699083491089440792653673919115236582454429727 : Rat) / (7343292236328125 * 2 ^ 429)), ((15269263905820033393754984832021509705404451527919214934371027669164722082542338966070842919584963434885747756448056293609800547162423451844638689 : Rat) / (7343292236328125 * 2 ^ 429))⟩
def q11EdgeS003G015082F01AtanValue : QI := ⟨((1649145507747 : Rat) / 1099511627776), ((1649145507749 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4715948f1c2fa36f : q11EdgeS003G015082F01AtanSeries.lo = N3.frac (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347) (((385 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c762e2af1bdca5bd : q11EdgeS003G015082F01AtanSeries.hi = N3.frac (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357) (((385 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanSeries_exact : atser q11EdgeS003G015082F01AtanRatio = q11EdgeS003G015082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082F01AtanRatio q11EdgeS003G015082F01AtanDown q11EdgeS003G015082F01AtanUp q11EdgeS003G015082F01AtanH0 q11EdgeS003G015082F01AtanP6 q11EdgeS003G015082F01AtanSeries
    q11EdgeS003G015082F01AtanDown_exact q11EdgeS003G015082F01AtanUp_exact q11EdgeS003G015082F01AtanH0_exact q11EdgeS003G015082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F01AtanDown = N3.frac (610111281) (8589934592) := rfl
  have hBridge5 : q11EdgeS003G015082F01AtanUp = N3.frac (78094243969) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G015082F01AtanH0 = N3.frac (840679756797833008986028342902896095189888879829008085453513734662018031672323906438986429978908753213) (((385 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_61cd075aff9d49dc
  have hBridge7 : q11EdgeS003G015082F01AtanP6 = N3.frac (2660165534774918884700566688654042157352763063449959424581270812424507104563771957952681519322250417309761) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_9ec1a234ed0e0405
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt10 : (0 : Int) * 8589934592 ≤ (610111281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610111281 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G015082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (610111281 : Int) * (840679756797833008986028342902896095189888879829008085453513734662018031672323906438986429978908753213 : Int) * (((385 * 2 ^ 363 : Nat) : Int) : Int) = (512908203330694355136550263390793195246201042720131183975400730605737923348700110804414159136048822404896295853 : Int) * 8589934592 * ((385 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanH0) = N3.frac (512908203330694355136550263390793195246201042720131183975400730605737923348700110804414159136048822404896295853) (((385 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (610111281 : Int) * (2660165534774918884700566688654042157352763063449959424581270812424507104563771957952681519322250417309761 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (1622997002093575807415754043840645826450497841530939023929302023976226745359003855458388659138724453907642857513841 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanP6) = N3.frac (1622997002093575807415754043840645826450497841530939023929302023976226745359003855458388659138724453907642857513841) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622997002093575807415754043840645826450497841530939023929302023976226745359003855458388659138724453907642857513841 : Int) * 1 * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (124845923237967369801211849526203525111576757040841463379177078767402057335307988881414512241440342608280219808757 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanP6) / (13 : Rat)) = N3.frac (124845923237967369801211849526203525111576757040841463379177078767402057335307988881414512241440342608280219808757) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((512908203330694355136550263390793195246201042720131183975400730605737923348700110804414159136048822404896295853 : Int) * ((1 * 2 ^ 429 : Nat) : Int) - (124845923237967369801211849526203525111576757040841463379177078767402057335307988881414512241440342608280219808757 : Int) * ((385 * 2 ^ 363 : Nat) : Int)) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347 : Int) * ((385 * 2 ^ 363 : Nat) : Int) * ((1 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanH0) - ((q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanP6) / (13 : Rat))) = N3.frac (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((512908203330694355136550263390793195246201042720131183975400730605737923348700110804414159136048822404896295853 : Int) * ((1 * 2 ^ 429 : Nat) : Int) + (124845923237967369801211849526203525111576757040841463379177078767402057335307988881414512241440342608280219808757 : Int) * ((385 * 2 ^ 363 : Nat) : Int)) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (37845945440590047262171112373277055055485082835448148691066061213655419503066701784273371883179073512124872784524997797100267365237 : Int) * ((385 * 2 ^ 363 : Nat) : Int) * ((1 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanH0) + ((q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanP6) / (13 : Rat))) = N3.frac (37845945440590047262171112373277055055485082835448148691066061213655419503066701784273371883179073512124872784524997797100267365237) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((78094243969 : Int) * 8589934592 - (610111281 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge43 : (q11EdgeS003G015082F01AtanUp - q11EdgeS003G015082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((37845945440590047262171112373277055055485082835448148691066061213655419503066701784273371883179073512124872784524997797100267365237 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanH0) + ((q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G015082F01AtanUp - q11EdgeS003G015082F01AtanDown)) = N3.frac (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G015082F01AtanSeries.lo = N3.frac (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347) (((385 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_4715948f1c2fa36f
  have hBridge52 : q11EdgeS003G015082F01AtanSeries.hi = N3.frac (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357) (((385 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_c762e2af1bdca5bd
  have hInt53 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347 : Int) * ((385 * 2 ^ 429 : Nat) : Int) = (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347 : Int) * ((385 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanH0) - ((q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanP6) / (13 : Rat))) = q11EdgeS003G015082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) = (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanH0) + ((q11EdgeS003G015082F01AtanDown * q11EdgeS003G015082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G015082F01AtanUp - q11EdgeS003G015082F01AtanDown)) = q11EdgeS003G015082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_90f6b11c5c0ebc2b : q11EdgeS003G015082F01AtanShifted.lo = N3.frac (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347) (((385 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72ad23b84cb3df1f : q11EdgeS003G015082F01AtanShifted.hi = N3.frac (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357) (((385 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanShifted_exact : atanS q11EdgeS003G015082F01AtanReduced = q11EdgeS003G015082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082F01AtanReduced q11EdgeS003G015082F01AtanRatio q11EdgeS003G015082F01AtanIndex q11EdgeS003G015082F01AtanSeries q11EdgeS003G015082F01AtanShifted
    q11EdgeS003G015082F01AtanIndex_exact q11EdgeS003G015082F01AtanRatio_exact q11EdgeS003G015082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F01AtanSeries.lo = N3.frac (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347) (((385 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_4715948f1c2fa36f
  have hBridge5 : q11EdgeS003G015082F01AtanSeries.hi = N3.frac (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357) (((385 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_c762e2af1bdca5bd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 429 : Nat) : Int) + (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347 : Int) * 1) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347 : Int) * 1 * ((385 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G015082F01AtanSeries.lo) = N3.frac (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 429 : Nat) : Int) + (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357 : Int) * 1) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357 : Int) * 1 * ((385 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G015082F01AtanSeries.hi) = N3.frac (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G015082F01AtanShifted.lo = N3.frac (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347) (((385 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_90f6b11c5c0ebc2b
  have hBridge17 : q11EdgeS003G015082F01AtanShifted.hi = N3.frac (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357) (((385 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_72ad23b84cb3df1f
  have hInt18 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347 : Int) * ((385 * 2 ^ 429 : Nat) : Int) = (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347 : Int) * ((385 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G015082F01AtanSeries.lo) = q11EdgeS003G015082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) = (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G015082F01AtanSeries.hi) = q11EdgeS003G015082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G015082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_93993e2aabb1ff38 : q11EdgeS003G015082F01AtanPositive.lo = N3.frac (15269263905810772665865558261141357784904609300917440406507093601707043318300308921741188858636649204699083491089440792653673919115236582454429727) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5036eda5208ff1d7 : q11EdgeS003G015082F01AtanPositive.hi = N3.frac (15269263905820033393754984832021509705404451527919214934371027669164722082542338966070842919584963434885747756448056293609800547162423451844638689) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS003G015082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F01AtanPositive_exact : atanP q11EdgeS003G015082F01AtanMagnitude = q11EdgeS003G015082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082F01AtanMagnitude q11EdgeS003G015082F01AtanReduced q11EdgeS003G015082F01AtanShifted q11EdgeS003G015082F01AtanPositive
    q11EdgeS003G015082F01AtanReduced_exact q11EdgeS003G015082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F01AtanMagnitude = N3.frac (19632092150254481989381) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (1 : Int) * 1394394888850000000000 < (19632092150254481989381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18237697261404481989380 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082F01AtanShifted.lo = N3.frac (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347) (((385 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_90f6b11c5c0ebc2b
  have hBridge24 : q11EdgeS003G015082F01AtanShifted.hi = N3.frac (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357) (((385 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_72ad23b84cb3df1f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 429 : Nat) : Int) - (37845945441075479978510692357172332829518852157526731078878195516604542477807009076498217517911697272385054945219735453940847338357 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) = (15269263905810772665865558261141357784904609300917440406507093601707043318300308921741188858636649204699083491089440792653673919115236582454429727 : Int) * 100000000000000000000 * ((385 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082F01AtanShifted.hi) = N3.frac (15269263905810772665865558261141357784904609300917440406507093601707043318300308921741188858636649204699083491089440792653673919115236582454429727) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 429 : Nat) : Int) - (37845945440589951130810219138402308122360947658733812776963139765728617536716050884689223696027634822950446875461189421331014622347 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) = (15269263905820033393754984832021509705404451527919214934371027669164722082542338966070842919584963434885747756448056293609800547162423451844638689 : Int) * 200000000000000000000 * ((385 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082F01AtanShifted.lo) = N3.frac (15269263905820033393754984832021509705404451527919214934371027669164722082542338966070842919584963434885747756448056293609800547162423451844638689) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082F01AtanPositive.lo = N3.frac (15269263905810772665865558261141357784904609300917440406507093601707043318300308921741188858636649204699083491089440792653673919115236582454429727) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_93993e2aabb1ff38
  have hBridge46 : q11EdgeS003G015082F01AtanPositive.hi = N3.frac (15269263905820033393754984832021509705404451527919214934371027669164722082542338966070842919584963434885747756448056293609800547162423451844638689) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_5036eda5208ff1d7
  have hInt47 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (15269263905810772665865558261141357784904609300917440406507093601707043318300308921741188858636649204699083491089440792653673919115236582454429727 : Int) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) = (15269263905810772665865558261141357784904609300917440406507093601707043318300308921741188858636649204699083491089440792653673919115236582454429727 : Int) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082F01AtanShifted.hi) = q11EdgeS003G015082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (15269263905820033393754984832021509705404451527919214934371027669164722082542338966070842919584963434885747756448056293609800547162423451844638689 : Int) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) = (15269263905820033393754984832021509705404451527919214934371027669164722082542338966070842919584963434885747756448056293609800547162423451844638689 : Int) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082F01AtanShifted.lo) = q11EdgeS003G015082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082F01AtanValue_exact : atanI q11EdgeS003G015082F01AtanArgument = q11EdgeS003G015082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082F01AtanArgument q11EdgeS003G015082F01AtanMagnitude q11EdgeS003G015082F01AtanPositive q11EdgeS003G015082F01AtanValue
    q11EdgeS003G015082F01AtanMagnitude_exact q11EdgeS003G015082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F01AtanArgument = N3.frac (19632092150254481989381) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (0 : Int) * 1394394888850000000000 ≤ (19632092150254481989381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19632092150254481989381 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082F01AtanPositive.lo = N3.frac (15269263905810772665865558261141357784904609300917440406507093601707043318300308921741188858636649204699083491089440792653673919115236582454429727) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_93993e2aabb1ff38
  have hBridge10 : q11EdgeS003G015082F01AtanPositive.hi = N3.frac (15269263905820033393754984832021509705404451527919214934371027669164722082542338966070842919584963434885747756448056293609800547162423451844638689) (((7343292236328125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_5036eda5208ff1d7
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1649145507747 : Int) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) ≤ (15269263905810772665865558261141357784904609300917440406507093601707043318300308921741188858636649204699083491089440792653673919115236582454429727 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2721728544086078043268381139818003479163779938082490180826202343808210123727993189583156101882926623584751713023214954614163697813270475573297152 rfl
  have hInt13 : (15269263905810772665865558261141357784904609300917440406507093601707043318300308921741188858636649204699083491089440792653673919115236582454429727 : Int) * 1099511627776 < ((1649145507747 : Int)+1) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7458533375283750380591114603886670534193652179567440596157389103417639061311201536124757738888688763068152952162144763271378702186729524426702847 rfl
  have hBridge14 : (rdn q11EdgeS003G015082F01AtanPositive.lo) = N3.frac (1649145507747) 1099511627776 := root129_rdn_cert (1649145507747 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1649145507749 : Int)-1) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) < (15269263905820033393754984832021509705404451527919214934371027669164722082542338966070842919584963434885747756448056293609800547162423451844638689 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2723744620810259507070564515067400027708358992640574157375578958844957814284173764124935696794893968994384889814328400869152198695434800976625663 rfl
  have hInt17 : (15269263905820033393754984832021509705404451527919214934371027669164722082542338966070842919584963434885747756448056293609800547162423451844638689 : Int) * 1099511627776 ≤ (1649145507749 : Int) * ((7343292236328125 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7456517298559568916788931228637273985649073125009356619608012488380891370755020961582978143976721417658519775371031317016390201304565199023374336 rfl
  have hBridge18 : (rup q11EdgeS003G015082F01AtanPositive.hi) = N3.frac (1649145507749) 1099511627776 := root129_rup_cert (1649145507749 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082F01AtanValue.lo = N3.frac (1649145507747) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G015082F01AtanValue.hi = N3.frac (1649145507749) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649145507747 : Int) * 1099511627776 = (1649145507747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082F01AtanPositive.lo) = q11EdgeS003G015082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649145507749 : Int) * 1099511627776 = (1649145507749 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082F01AtanPositive.hi) = q11EdgeS003G015082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082F01 : EV := ⟨⟨((1965599780599 : Rat) / 1099511627776), ((1965599780605 : Rat) / 1099511627776)⟩, ⟨((2980824250091 : Rat) / 2199023255552), ((2980824250093 : Rat) / 2199023255552)⟩, ⟨((1649145507747 : Rat) / 1099511627776), ((1649145507749 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G015082F01AtU_exact : edge q11EdgeS003G015082F01U q11EdgeS003G015082Y = q11EdgeS003G015082F01 := by
  refine q11Edge082_exact q11EdgeS003G015082F01U q11EdgeS003G015082Y q11EdgeS003G015082F01LogArgument q11EdgeS003G015082F01AtanArgument q11EdgeS003G015082F01LogValue q11EdgeS003G015082F01AtanValue q11EdgeS003G015082F01
    q11EdgeS003G015082F01LogArgument_exact q11EdgeS003G015082F01AtanArgument_exact q11EdgeS003G015082F01LogValue_exact q11EdgeS003G015082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F01U = N3.frac (19632092150254481989381) (5074153319198756845000) := rfl
  have hBridge5 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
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
  have hInt17 : 0 < (5074153319198756845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5074153319198756844999 rfl
  have hInt18 : (0 : Int) * 5074153319198756845000 ≤ (19632092150254481989381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19632092150254481989381 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082F01LogValue.lo = N3.frac (2980824250091) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G015082F01LogValue.hi = N3.frac (2980824250093) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2980824250091 : Int) * (2199023255552 : Int) = (2980824250091 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.lo) = N3.frac (2980824250091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2980824250093 : Int) * (2199023255552 : Int) = (2980824250093 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.hi) = N3.frac (2980824250093) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082F01AtanValue.lo = N3.frac (1649145507747) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G015082F01AtanValue.hi = N3.frac (1649145507749) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2980824250091 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (781800994539 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.lo) - (1 : Rat)) = N3.frac (781800994539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19632092150254481989381 : Int) * (781800994539 : Int) * (11158181151154436901443144253440000 : Int) = (15348389167950249041240329036990359 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.lo) - (1 : Rat))) = N3.frac (15348389167950249041240329036990359) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (1649145507747 : Int) * (8717329024339403829252456448 : Int) = (3593062604644304498313984375 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082F01AtanValue.lo) = N3.frac (3593062604644304498313984375) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15348389167950249041240329036990359 : Int) * 8717329024339403829252456448 + (3593062604644304498313984375 : Int) * 11158181151154436901443144253440000) * (11158181151154436901443144253440000 : Int) = (19947509301894958799082229036990359 : Int) * 11158181151154436901443144253440000 * 8717329024339403829252456448 := rfl
  have hBridge57 : ((q11EdgeS003G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F01AtanValue.lo)) = N3.frac (19947509301894958799082229036990359) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2980824250093 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (781800994541 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.hi) - (1 : Rat)) = N3.frac (781800994541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19632092150254481989381 : Int) * (781800994541 : Int) * (11158181151154436901443144253440000 : Int) = (15348389167989513225540838000969121 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.hi) - (1 : Rat))) = N3.frac (15348389167989513225540838000969121) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (1649145507749 : Int) * (8717329024339403829252456448 : Int) = (3593062604648661982341640625 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082F01AtanValue.hi) = N3.frac (3593062604648661982341640625) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15348389167989513225540838000969121 : Int) * 8717329024339403829252456448 + (3593062604648661982341640625 : Int) * 11158181151154436901443144253440000) * (11158181151154436901443144253440000 : Int) = (19947509301939800562938138000969121 : Int) * 11158181151154436901443144253440000 * 8717329024339403829252456448 := rfl
  have hBridge77 : ((q11EdgeS003G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F01AtanValue.hi)) = N3.frac (19947509301939800562938138000969121) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11158181151154436901443144253440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1965599780599 : Int) * 11158181151154436901443144253440000 ≤ (19947509301894958799082229036990359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10369121505322052301350889098051584 rfl
  have hInt80 : (19947509301894958799082229036990359 : Int) * 1099511627776 < ((1965599780599 : Int)+1) * 11158181151154436901443144253440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789059645832384600092255155388415 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F01AtanValue.lo))) = N3.frac (1965599780599) 1099511627776 := root129_rdn_cert (1965599780599 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11158181151154436901443144253440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1965599780605 : Int)-1) * 11158181151154436901443144253440000 < (19947509301939800562938138000969121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3882256519107335094493523944144895 rfl
  have hInt84 : (19947509301939800562938138000969121 : Int) * 1099511627776 ≤ (1965599780605 : Int) * 11158181151154436901443144253440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7275924632047101806949620309295104 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F01AtanValue.hi))) = N3.frac (1965599780605) 1099511627776 := root129_rup_cert (1965599780605 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082F01.g.lo = N3.frac (1965599780599) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1965599780599 : Int) * 1099511627776 = (1965599780599 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F01AtanValue.lo))) = q11EdgeS003G015082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082F01.g.hi = N3.frac (1965599780605) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1965599780605 : Int) * 1099511627776 = (1965599780605 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F01AtanValue.hi))) = q11EdgeS003G015082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082F01.l.lo = N3.frac (2980824250091) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2980824250091 : Int) * 2199023255552 = (2980824250091 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.lo) = q11EdgeS003G015082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082F01.l.hi = N3.frac (2980824250093) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2980824250093 : Int) * 2199023255552 = (2980824250093 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F01LogValue.hi) = q11EdgeS003G015082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082F01.a.lo = N3.frac (1649145507747) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1649145507747 : Int) * 1099511627776 = (1649145507747 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G015082F01AtanValue.lo = q11EdgeS003G015082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082F01.a.hi = N3.frac (1649145507749) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1649145507749 : Int) * 1099511627776 = (1649145507749 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G015082F01AtanValue.hi = q11EdgeS003G015082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082F01_exact : edge (q11EdgeS003G015082X + frequencyEdge 1) q11EdgeS003G015082Y = q11EdgeS003G015082F01 := by
  rw [q11EdgeS003G015082F01U_exact]
  exact q11EdgeS003G015082F01AtU_exact

end Li2Lean.P0.Q11Data
end
