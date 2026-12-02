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
def q11EdgeS003G015082E2U : Rat := ((1872555533058833031881 : Rat) / 5074153319198756845000)
def q11EdgeS003G015082E2LogArgument : Rat := ((5450801330440254182069825220786310762398161 : Rat) / 25747031906735761170500941393434354025000000)
def q11EdgeS003G015082E2AtanArgument : Rat := ((1872555533058833031881 : Rat) / 1394394888850000000000)
theorem q11EdgeS003G015082E2U_exact : q11EdgeS003G015082X - 2 = q11EdgeS003G015082E2U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 1 - (2 : Int) * 5074153319198756845000) * (5074153319198756845000 : Int) = (1872555533058833031881 : Int) * 5074153319198756845000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082X - (2 : Rat)) = N3.frac (1872555533058833031881) (5074153319198756845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082E2U = N3.frac (1872555533058833031881) (5074153319198756845000) := rfl
  have hInt9 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1872555533058833031881 : Int) * 5074153319198756845000 = (1872555533058833031881 : Int) * 5074153319198756845000 := rfl
  have hBridge12 : (q11EdgeS003G015082X - (2 : Rat)) = q11EdgeS003G015082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082E2LogArgument_exact : q11EdgeS003G015082E2U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082E2LogArgument := by
  have hBridge1 : q11EdgeS003G015082E2U = N3.frac (1872555533058833031881) (5074153319198756845000) := rfl
  have hInt2 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872555533058833031881 : Int) * (1872555533058833031881 : Int) * (25747031906735761170500941393434354025000000 : Int) = (3506464224389250327747325220786310762398161 : Int) * 5074153319198756845000 * 5074153319198756845000 := rfl
  have hBridge6 : (q11EdgeS003G015082E2U * q11EdgeS003G015082E2U) = N3.frac (3506464224389250327747325220786310762398161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2U ^ 2) = (q11EdgeS003G015082E2U * q11EdgeS003G015082E2U) := pow_two q11EdgeS003G015082E2U
  have hBridge8 : (q11EdgeS003G015082E2U ^ 2) = N3.frac (3506464224389250327747325220786310762398161) (25747031906735761170500941393434354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3506464224389250327747325220786310762398161 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 25747031906735761170500941393434354025000000) * (25747031906735761170500941393434354025000000 : Int) = (5450801330440254182069825220786310762398161 : Int) * 25747031906735761170500941393434354025000000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082E2U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (5450801330440254182069825220786310762398161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082E2LogArgument = N3.frac (5450801330440254182069825220786310762398161) (25747031906735761170500941393434354025000000) := rfl
  have hInt23 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5450801330440254182069825220786310762398161 : Int) * 25747031906735761170500941393434354025000000 = (5450801330440254182069825220786310762398161 : Int) * 25747031906735761170500941393434354025000000 := rfl
  have hBridge26 : ((q11EdgeS003G015082E2U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082E2AtanArgument_exact : q11EdgeS003G015082E2U / q11EdgeS003G015082Y = q11EdgeS003G015082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G015082E2U = N3.frac (1872555533058833031881) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1872555533058833031881 : Int) * 1014830663839751369 * (1394394888850000000000 : Int) = (1872555533058833031881 : Int) * 5074153319198756845000 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082E2U / q11EdgeS003G015082Y) = N3.frac (1872555533058833031881) (1394394888850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082E2AtanArgument = N3.frac (1872555533058833031881) (1394394888850000000000) := rfl
  have hInt10 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1872555533058833031881 : Int) * 1394394888850000000000 = (1872555533058833031881 : Int) * 1394394888850000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082E2U / q11EdgeS003G015082Y) = q11EdgeS003G015082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082E2LogK : Int := -2
def q11EdgeS003G015082E2LogDown : Rat := ((232773216937 : Rat) / 274877906944)
def q11EdgeS003G015082E2LogUp : Rat := ((931092867749 : Rat) / 1099511627776)
def q11EdgeS003G015082E2LogY : Rat := ((-42104690007 : Rat) / 507651123881)
theorem q11EdgeS003G015082E2LogK_exact : logRed q11EdgeS003G015082E2LogArgument = q11EdgeS003G015082E2LogK := by
  have hBridge1 : q11EdgeS003G015082E2LogArgument = N3.frac (5450801330440254182069825220786310762398161) (25747031906735761170500941393434354025000000) := rfl
  have hInt2 : (25747031906735761170500941393434354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4404054322755765214830924118331131204251441 : Int) * 5450801330440254182069825220786310762398161 + (-932364757567573888043260878865671102491360 : Int) * 25747031906735761170500941393434354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082E2LogArgument.num = (5450801330440254182069825220786310762398161 : Int) ∧ q11EdgeS003G015082E2LogArgument.den = (25747031906735761170500941393434354025000000 : Nat) := N3.canonical hInt2 (4404054322755765214830924118331131204251441) (-932364757567573888043260878865671102491360) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5450801330440254182069825220786310762398161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5450801330440254182069825220786310762398161 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5450801330440254182069825220786310762398161 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25747031906735761170500941393434354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25747031906735761170500941393434354025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25747031906735761170500941393434354025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3218378988341970146312617674179294253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5450801330440254182069825220786310762398161 : Int) * 8 * (3218378988341970146312617674179294253125000 : Int) = (5450801330440254182069825220786310762398161 : Int) * 25747031906735761170500941393434354025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G015082E2LogArgument / pow2z (-3 : Int)) = N3.frac (5450801330440254182069825220786310762398161) (3218378988341970146312617674179294253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3218378988341970146312617674179294253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3218378988341970146312617674179294253124999 rfl
  have hInt42 : (4 : Int) * 3218378988341970146312617674179294253125000 < (5450801330440254182069825220786310762398161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3478888037952881960959004965641755274694482 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G015082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G015082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5450801330440254182069825220786310762398161 : Int) - (Nat.log2 25747031906735761170500941393434354025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G015082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G015082E2LogDown_exact : rdn (q11EdgeS003G015082E2LogArgument / pow2z q11EdgeS003G015082E2LogK) = q11EdgeS003G015082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G015082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G015082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G015082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G015082E2LogArgument = N3.frac (5450801330440254182069825220786310762398161) (25747031906735761170500941393434354025000000) := rfl
  have hInt11 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5450801330440254182069825220786310762398161 : Int) * 4 * (6436757976683940292625235348358588506250000 : Int) = (5450801330440254182069825220786310762398161 : Int) * 25747031906735761170500941393434354025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082E2LogArgument / pow2z q11EdgeS003G015082E2LogK) = N3.frac (5450801330440254182069825220786310762398161) (6436757976683940292625235348358588506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6436757976683940292625235348358588506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (931092867748 : Int) * 6436757976683940292625235348358588506250000 ≤ (5450801330440254182069825220786310762398161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5486247965948325461957180092405453113919936 rfl
  have hInt19 : (5450801330440254182069825220786310762398161 : Int) * 1099511627776 < ((931092867748 : Int)+1) * 6436757976683940292625235348358588506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 950510010735614830668055255953135392330063 rfl
  have hBridge20 : (rdn (q11EdgeS003G015082E2LogArgument / pow2z q11EdgeS003G015082E2LogK)) = N3.frac (931092867748) 1099511627776 := root129_rdn_cert (931092867748 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G015082E2LogDown = N3.frac (232773216937) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (931092867748 : Int) * 274877906944 = (232773216937 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G015082E2LogArgument / pow2z q11EdgeS003G015082E2LogK)) = q11EdgeS003G015082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G015082E2LogUp_exact : rup (q11EdgeS003G015082E2LogArgument / pow2z q11EdgeS003G015082E2LogK) = q11EdgeS003G015082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G015082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G015082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G015082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G015082E2LogArgument = N3.frac (5450801330440254182069825220786310762398161) (25747031906735761170500941393434354025000000) := rfl
  have hInt18 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5450801330440254182069825220786310762398161 : Int) * 4 * (6436757976683940292625235348358588506250000 : Int) = (5450801330440254182069825220786310762398161 : Int) * 25747031906735761170500941393434354025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G015082E2LogArgument / pow2z q11EdgeS003G015082E2LogK) = N3.frac (5450801330440254182069825220786310762398161) (6436757976683940292625235348358588506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6436757976683940292625235348358588506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((931092867749 : Int)-1) * 6436757976683940292625235348358588506250000 < (5450801330440254182069825220786310762398161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5486247965948325461957180092405453113919935 rfl
  have hInt26 : (5450801330440254182069825220786310762398161 : Int) * 1099511627776 ≤ (931092867749 : Int) * 6436757976683940292625235348358588506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 950510010735614830668055255953135392330064 rfl
  have hBridge27 : (rup (q11EdgeS003G015082E2LogArgument / pow2z q11EdgeS003G015082E2LogK)) = N3.frac (931092867749) 1099511627776 := root129_rup_cert (931092867749 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G015082E2LogUp = N3.frac (931092867749) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (931092867749 : Int) * 1099511627776 = (931092867749 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G015082E2LogArgument / pow2z q11EdgeS003G015082E2LogK)) = q11EdgeS003G015082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G015082E2LogY_exact : logCoordinate q11EdgeS003G015082E2LogDown = q11EdgeS003G015082E2LogY := by
  have hBridge1 : q11EdgeS003G015082E2LogDown = N3.frac (232773216937) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((232773216937 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-42104690007 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082E2LogDown - (1 : Rat)) = N3.frac (-42104690007) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((232773216937 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (507651123881 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082E2LogDown + (1 : Rat)) = N3.frac (507651123881) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-42104690007 : Int) * 274877906944 * (507651123881 : Int) = (-42104690007 : Int) * 274877906944 * (507651123881 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082E2LogDown - (1 : Rat)) / (q11EdgeS003G015082E2LogDown + (1 : Rat))) = N3.frac (-42104690007) (507651123881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082E2LogDown = ((q11EdgeS003G015082E2LogDown - (1 : Rat)) / (q11EdgeS003G015082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082E2LogDown = N3.frac (-42104690007) (507651123881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt23 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-42104690007 : Int) * 507651123881 = (-42104690007 : Int) * 507651123881 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082E2LogDown = q11EdgeS003G015082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082E2LogH0 : Rat := ((438644894843045570545698136030699314897043593508115088500164271821421981218948239834963578705278390182689590640961269452 : Rat) / 437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385)
def q11EdgeS003G015082E2LogH1 : Rat := ((1705223081388802203348048440234842198755053920862361737397233333875819848528310297331135936449249 : Rat) / 5094537932467566810107244550383727705718098106958966339804053683270547601809835059140220148908355)
def q11EdgeS003G015082E2LogH2 : Rat := ((1324411668102647815017887869983088473221858723024915047228716229682710112 : Rat) / 6589505753286962685090393154808276242458370623657205512984858796721723185)
def q11EdgeS003G015082E2LogH3 : Rat := ((734487745341413424418464061777568658665135109655 : Rat) / 5113898844000225524851085808302085090944708583917)
def q11EdgeS003G015082E2LogH4 : Rat := ((2850761543639336584464212 : Rat) / 25513256694186598441713939)
def q11EdgeS003G015082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082E2LogP1 : Rat := ((1772804920585565660049 : Rat) / 257709663577642408502161)
def q11EdgeS003G015082E2LogP2 : Rat := ((3142837286452393766578716424388621034682401 : Rat) / 66414270701301630192871244263663442739541669921)
def q11EdgeS003G015082E2LogP3 : Rat := ((5571637406022590605236184085983674681862771207671645462649097649 : Rat) / 17115599359186916065169852350151366863528235386122611722038594277199281)
def q11EdgeS003G015082E2LogP4 : Rat := ((9877426209115445791319801385217594045532855796318098531740516473505667920910939124801 : Rat) / 4410855352785772129962982294704526152136881477886550943553293232268872382519337713541316146241)
def q11EdgeS003G015082E2LogP5 : Rat := ((17510749786240692744571015104371624607461875746123421826401306638275151043681588019318526418878555950775249 : Rat) / 1136720049056064556345374825744632281370711742647527115475645799093976514472625642432459688517740038556552245640526801)
def q11EdgeS003G015082E2LogP6 : Rat := ((31043143384190142158316715771782061433446801023811136942962008157557982299979488261829519002058628357674305111112765433937327201 : Rat) / 292943741424199571851450791836169336975626853224098703454782601220145361452749559270672353250312911925859781901489919879376298941269386916961)
theorem q11EdgeS003G015082E2LogH6_exact : hsum (q11EdgeS003G015082E2LogY ^ 2) 6 0 = q11EdgeS003G015082E2LogH6 := by
  have hBridge1 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt2 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge6 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge8 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082E2LogH5_exact : hsum (q11EdgeS003G015082E2LogY ^ 2) 5 1 = q11EdgeS003G015082E2LogH5 := by
  have hBridge1 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt2 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge6 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge8 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1772804920585565660049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 257709663577642408502161 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH6)) = q11EdgeS003G015082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082E2LogY ^ 2) 5 0 q11EdgeS003G015082E2LogH6 q11EdgeS003G015082E2LogH5 q11EdgeS003G015082E2LogH6_exact hBridge32
theorem q11EdgeS003G015082E2LogH4_exact : hsum (q11EdgeS003G015082E2LogY ^ 2) 4 2 = q11EdgeS003G015082E2LogH4 := by
  have hBridge1 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt2 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge6 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge8 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E2LogH4 = N3.frac (2850761543639336584464212) (25513256694186598441713939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2834806299354066493523771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1772804920585565660049 : Int) * (1 : Int) * (2834806299354066493523771 : Int) = (1772804920585565660049 : Int) * 257709663577642408502161 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH5) = N3.frac (1772804920585565660049) (2834806299354066493523771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2834806299354066493523771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25513256694186598441713939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2834806299354066493523771 + (1772804920585565660049 : Int) * 9) * (25513256694186598441713939 : Int) = (2850761543639336584464212 : Int) * 9 * 2834806299354066493523771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH5)) = N3.frac (2850761543639336584464212) (25513256694186598441713939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25513256694186598441713939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25513256694186598441713939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2850761543639336584464212 : Int) * 25513256694186598441713939 = (2850761543639336584464212 : Int) * 25513256694186598441713939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH5)) = q11EdgeS003G015082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082E2LogY ^ 2) 4 1 q11EdgeS003G015082E2LogH5 q11EdgeS003G015082E2LogH4 q11EdgeS003G015082E2LogH5_exact hBridge32
theorem q11EdgeS003G015082E2LogH3_exact : hsum (q11EdgeS003G015082E2LogY ^ 2) 3 3 = q11EdgeS003G015082E2LogH3 := by
  have hBridge1 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt2 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge6 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge8 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E2LogH3 = N3.frac (734487745341413424418464061777568658665135109655) (5113898844000225524851085808302085090944708583917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082E2LogH4 = N3.frac (2850761543639336584464212) (25513256694186598441713939) := rfl
  have hInt19 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25513256694186598441713939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (730556977714317932121583686900297870134958369131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1772804920585565660049 : Int) * (2850761543639336584464212 : Int) * (730556977714317932121583686900297870134958369131 : Int) = (561538232442213185268624982467255504310962932 : Int) * 257709663577642408502161 * 25513256694186598441713939 := rfl
  have hBridge23 : ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH4) = N3.frac (561538232442213185268624982467255504310962932) (730556977714317932121583686900297870134958369131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (730556977714317932121583686900297870134958369131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5113898844000225524851085808302085090944708583917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 730556977714317932121583686900297870134958369131 + (561538232442213185268624982467255504310962932 : Int) * 7) * (5113898844000225524851085808302085090944708583917 : Int) = (734487745341413424418464061777568658665135109655 : Int) * 7 * 730556977714317932121583686900297870134958369131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH4)) = N3.frac (734487745341413424418464061777568658665135109655) (5113898844000225524851085808302085090944708583917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5113898844000225524851085808302085090944708583917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5113898844000225524851085808302085090944708583917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (734487745341413424418464061777568658665135109655 : Int) * 5113898844000225524851085808302085090944708583917 = (734487745341413424418464061777568658665135109655 : Int) * 5113898844000225524851085808302085090944708583917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH4)) = q11EdgeS003G015082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082E2LogY ^ 2) 3 2 q11EdgeS003G015082E2LogH4 q11EdgeS003G015082E2LogH3 q11EdgeS003G015082E2LogH4_exact hBridge32
theorem q11EdgeS003G015082E2LogH2_exact : hsum (q11EdgeS003G015082E2LogY ^ 2) 2 4 = q11EdgeS003G015082E2LogH2 := by
  have hBridge1 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt2 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge6 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge8 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E2LogH2 = N3.frac (1324411668102647815017887869983088473221858723024915047228716229682710112) (6589505753286962685090393154808276242458370623657205512984858796721723185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082E2LogH3 = N3.frac (734487745341413424418464061777568658665135109655) (5113898844000225524851085808302085090944708583917) := rfl
  have hInt19 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5113898844000225524851085808302085090944708583917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1317901150657392537018078630961655248491674124731441102596971759344344637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1772804920585565660049 : Int) * (734487745341413424418464061777568658665135109655 : Int) * (1317901150657392537018078630961655248491674124731441102596971759344344637 : Int) = (1302103489051055599961847804286644946036919658694788926348894067673095 : Int) * 257709663577642408502161 * 5113898844000225524851085808302085090944708583917 := rfl
  have hBridge23 : ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH3) = N3.frac (1302103489051055599961847804286644946036919658694788926348894067673095) (1317901150657392537018078630961655248491674124731441102596971759344344637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1317901150657392537018078630961655248491674124731441102596971759344344637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6589505753286962685090393154808276242458370623657205512984858796721723185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1317901150657392537018078630961655248491674124731441102596971759344344637 + (1302103489051055599961847804286644946036919658694788926348894067673095 : Int) * 5) * (6589505753286962685090393154808276242458370623657205512984858796721723185 : Int) = (1324411668102647815017887869983088473221858723024915047228716229682710112 : Int) * 5 * 1317901150657392537018078630961655248491674124731441102596971759344344637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH3)) = N3.frac (1324411668102647815017887869983088473221858723024915047228716229682710112) (6589505753286962685090393154808276242458370623657205512984858796721723185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6589505753286962685090393154808276242458370623657205512984858796721723185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6589505753286962685090393154808276242458370623657205512984858796721723185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1324411668102647815017887869983088473221858723024915047228716229682710112 : Int) * 6589505753286962685090393154808276242458370623657205512984858796721723185 = (1324411668102647815017887869983088473221858723024915047228716229682710112 : Int) * 6589505753286962685090393154808276242458370623657205512984858796721723185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH3)) = q11EdgeS003G015082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082E2LogY ^ 2) 2 3 q11EdgeS003G015082E2LogH3 q11EdgeS003G015082E2LogH2 q11EdgeS003G015082E2LogH3_exact hBridge32
theorem q11EdgeS003G015082E2LogH1_exact : hsum (q11EdgeS003G015082E2LogY ^ 2) 1 5 = q11EdgeS003G015082E2LogH1 := by
  have hBridge1 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt2 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge6 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge8 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E2LogH1 = N3.frac (1705223081388802203348048440234842198755053920862361737397233333875819848528310297331135936449249) (5094537932467566810107244550383727705718098106958966339804053683270547601809835059140220148908355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082E2LogH2 = N3.frac (1324411668102647815017887869983088473221858723024915047228716229682710112) (6589505753286962685090393154808276242458370623657205512984858796721723185) := rfl
  have hInt19 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6589505753286962685090393154808276242458370623657205512984858796721723185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1698179310822522270035748183461242568572699368986322113268017894423515867269945019713406716302785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1772804920585565660049 : Int) * (1324411668102647815017887869983088473221858723024915047228716229682710112 : Int) * (1698179310822522270035748183461242568572699368986322113268017894423515867269945019713406716302785 : Int) = (2347923522093311104100085591199876727451517292013208043071813150767993752788425872576406715488 : Int) * 257709663577642408502161 * 6589505753286962685090393154808276242458370623657205512984858796721723185 := rfl
  have hBridge23 : ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH2) = N3.frac (2347923522093311104100085591199876727451517292013208043071813150767993752788425872576406715488) (1698179310822522270035748183461242568572699368986322113268017894423515867269945019713406716302785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1698179310822522270035748183461242568572699368986322113268017894423515867269945019713406716302785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5094537932467566810107244550383727705718098106958966339804053683270547601809835059140220148908355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1698179310822522270035748183461242568572699368986322113268017894423515867269945019713406716302785 + (2347923522093311104100085591199876727451517292013208043071813150767993752788425872576406715488 : Int) * 3) * (5094537932467566810107244550383727705718098106958966339804053683270547601809835059140220148908355 : Int) = (1705223081388802203348048440234842198755053920862361737397233333875819848528310297331135936449249 : Int) * 3 * 1698179310822522270035748183461242568572699368986322113268017894423515867269945019713406716302785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH2)) = N3.frac (1705223081388802203348048440234842198755053920862361737397233333875819848528310297331135936449249) (5094537932467566810107244550383727705718098106958966339804053683270547601809835059140220148908355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5094537932467566810107244550383727705718098106958966339804053683270547601809835059140220148908355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5094537932467566810107244550383727705718098106958966339804053683270547601809835059140220148908355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1705223081388802203348048440234842198755053920862361737397233333875819848528310297331135936449249 : Int) * 5094537932467566810107244550383727705718098106958966339804053683270547601809835059140220148908355 = (1705223081388802203348048440234842198755053920862361737397233333875819848528310297331135936449249 : Int) * 5094537932467566810107244550383727705718098106958966339804053683270547601809835059140220148908355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH2)) = q11EdgeS003G015082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082E2LogY ^ 2) 1 4 q11EdgeS003G015082E2LogH2 q11EdgeS003G015082E2LogH1 q11EdgeS003G015082E2LogH2_exact hBridge32
theorem q11EdgeS003G015082E2LogH0_exact : hsum (q11EdgeS003G015082E2LogY ^ 2) 0 6 = q11EdgeS003G015082E2LogH0 := by
  have hBridge1 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt2 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge6 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge8 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E2LogH0 = N3.frac (438644894843045570545698136030699314897043593508115088500164271821421981218948239834963578705278390182689590640961269452) (437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082E2LogH1 = N3.frac (1705223081388802203348048440234842198755053920862361737397233333875819848528310297331135936449249) (5094537932467566810107244550383727705718098106958966339804053683270547601809835059140220148908355) := rfl
  have hInt19 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5094537932467566810107244550383727705718098106958966339804053683270547601809835059140220148908355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1772804920585565660049 : Int) * (1705223081388802203348048440234842198755053920862361737397233333875819848528310297331135936449249 : Int) * (437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 : Int) = (1007675956460716352728828119015886569319572588817149042040639170241023146987367498466598625948475338416976069358451067 : Int) * 257709663577642408502161 * 5094537932467566810107244550383727705718098106958966339804053683270547601809835059140220148908355 := rfl
  have hBridge23 : ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH1) = N3.frac (1007675956460716352728828119015886569319572588817149042040639170241023146987367498466598625948475338416976069358451067) (437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 + (1007675956460716352728828119015886569319572588817149042040639170241023146987367498466598625948475338416976069358451067 : Int) * 1) * (437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 : Int) = (438644894843045570545698136030699314897043593508115088500164271821421981218948239834963578705278390182689590640961269452 : Int) * 1 * 437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH1)) = N3.frac (438644894843045570545698136030699314897043593508115088500164271821421981218948239834963578705278390182689590640961269452) (437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (438644894843045570545698136030699314897043593508115088500164271821421981218948239834963578705278390182689590640961269452 : Int) * 437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 = (438644894843045570545698136030699314897043593508115088500164271821421981218948239834963578705278390182689590640961269452 : Int) * 437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082E2LogY ^ 2) * q11EdgeS003G015082E2LogH1)) = q11EdgeS003G015082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082E2LogY ^ 2) 0 5 q11EdgeS003G015082E2LogH1 q11EdgeS003G015082E2LogH0 q11EdgeS003G015082E2LogH1_exact hBridge32
theorem q11EdgeS003G015082E2LogP0_exact : (q11EdgeS003G015082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082E2LogP0 := by
  have hBridge1 : q11EdgeS003G015082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082E2LogP1_exact : (q11EdgeS003G015082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082E2LogP1 := by
  have hBridge1 : q11EdgeS003G015082E2LogP1 = N3.frac (1772804920585565660049) (257709663577642408502161) := rfl
  have hBridge2 : q11EdgeS003G015082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt4 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge8 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge10 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1772804920585565660049 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 1 * 257709663577642408502161 := rfl
  have hBridge15 : (q11EdgeS003G015082E2LogP0 * (q11EdgeS003G015082E2LogY ^ 2)) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1772804920585565660049 : Int) * 257709663577642408502161 = (1772804920585565660049 : Int) * 257709663577642408502161 := rfl
  have hBridge19 : (q11EdgeS003G015082E2LogP0 * (q11EdgeS003G015082E2LogY ^ 2)) = q11EdgeS003G015082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E2LogY ^ 2) 0 q11EdgeS003G015082E2LogP0 q11EdgeS003G015082E2LogP1 q11EdgeS003G015082E2LogP0_exact hBridge19
theorem q11EdgeS003G015082E2LogP2_exact : (q11EdgeS003G015082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082E2LogP2 := by
  have hBridge1 : q11EdgeS003G015082E2LogP2 = N3.frac (3142837286452393766578716424388621034682401) (66414270701301630192871244263663442739541669921) := rfl
  have hBridge2 : q11EdgeS003G015082E2LogP1 = N3.frac (1772804920585565660049) (257709663577642408502161) := rfl
  have hBridge3 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt4 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge8 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge10 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge9.trans hBridge8
  have hInt11 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66414270701301630192871244263663442739541669921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1772804920585565660049 : Int) * (1772804920585565660049 : Int) * (66414270701301630192871244263663442739541669921 : Int) = (3142837286452393766578716424388621034682401 : Int) * 257709663577642408502161 * 257709663577642408502161 := rfl
  have hBridge15 : (q11EdgeS003G015082E2LogP1 * (q11EdgeS003G015082E2LogY ^ 2)) = N3.frac (3142837286452393766578716424388621034682401) (66414270701301630192871244263663442739541669921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66414270701301630192871244263663442739541669921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (66414270701301630192871244263663442739541669921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3142837286452393766578716424388621034682401 : Int) * 66414270701301630192871244263663442739541669921 = (3142837286452393766578716424388621034682401 : Int) * 66414270701301630192871244263663442739541669921 := rfl
  have hBridge19 : (q11EdgeS003G015082E2LogP1 * (q11EdgeS003G015082E2LogY ^ 2)) = q11EdgeS003G015082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E2LogY ^ 2) 1 q11EdgeS003G015082E2LogP1 q11EdgeS003G015082E2LogP2 q11EdgeS003G015082E2LogP1_exact hBridge19
theorem q11EdgeS003G015082E2LogP3_exact : (q11EdgeS003G015082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082E2LogP3 := by
  have hBridge1 : q11EdgeS003G015082E2LogP3 = N3.frac (5571637406022590605236184085983674681862771207671645462649097649) (17115599359186916065169852350151366863528235386122611722038594277199281) := rfl
  have hBridge2 : q11EdgeS003G015082E2LogP2 = N3.frac (3142837286452393766578716424388621034682401) (66414270701301630192871244263663442739541669921) := rfl
  have hBridge3 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt4 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge8 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge10 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge9.trans hBridge8
  have hInt11 : (66414270701301630192871244263663442739541669921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17115599359186916065169852350151366863528235386122611722038594277199281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3142837286452393766578716424388621034682401 : Int) * (1772804920585565660049 : Int) * (17115599359186916065169852350151366863528235386122611722038594277199281 : Int) = (5571637406022590605236184085983674681862771207671645462649097649 : Int) * 66414270701301630192871244263663442739541669921 * 257709663577642408502161 := rfl
  have hBridge15 : (q11EdgeS003G015082E2LogP2 * (q11EdgeS003G015082E2LogY ^ 2)) = N3.frac (5571637406022590605236184085983674681862771207671645462649097649) (17115599359186916065169852350151366863528235386122611722038594277199281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17115599359186916065169852350151366863528235386122611722038594277199281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17115599359186916065169852350151366863528235386122611722038594277199281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5571637406022590605236184085983674681862771207671645462649097649 : Int) * 17115599359186916065169852350151366863528235386122611722038594277199281 = (5571637406022590605236184085983674681862771207671645462649097649 : Int) * 17115599359186916065169852350151366863528235386122611722038594277199281 := rfl
  have hBridge19 : (q11EdgeS003G015082E2LogP2 * (q11EdgeS003G015082E2LogY ^ 2)) = q11EdgeS003G015082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E2LogY ^ 2) 2 q11EdgeS003G015082E2LogP2 q11EdgeS003G015082E2LogP3 q11EdgeS003G015082E2LogP2_exact hBridge19
theorem q11EdgeS003G015082E2LogP4_exact : (q11EdgeS003G015082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082E2LogP4 := by
  have hBridge1 : q11EdgeS003G015082E2LogP4 = N3.frac (9877426209115445791319801385217594045532855796318098531740516473505667920910939124801) (4410855352785772129962982294704526152136881477886550943553293232268872382519337713541316146241) := rfl
  have hBridge2 : q11EdgeS003G015082E2LogP3 = N3.frac (5571637406022590605236184085983674681862771207671645462649097649) (17115599359186916065169852350151366863528235386122611722038594277199281) := rfl
  have hBridge3 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt4 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge8 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge10 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge9.trans hBridge8
  have hInt11 : (17115599359186916065169852350151366863528235386122611722038594277199281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4410855352785772129962982294704526152136881477886550943553293232268872382519337713541316146241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5571637406022590605236184085983674681862771207671645462649097649 : Int) * (1772804920585565660049 : Int) * (4410855352785772129962982294704526152136881477886550943553293232268872382519337713541316146241 : Int) = (9877426209115445791319801385217594045532855796318098531740516473505667920910939124801 : Int) * 17115599359186916065169852350151366863528235386122611722038594277199281 * 257709663577642408502161 := rfl
  have hBridge15 : (q11EdgeS003G015082E2LogP3 * (q11EdgeS003G015082E2LogY ^ 2)) = N3.frac (9877426209115445791319801385217594045532855796318098531740516473505667920910939124801) (4410855352785772129962982294704526152136881477886550943553293232268872382519337713541316146241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4410855352785772129962982294704526152136881477886550943553293232268872382519337713541316146241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4410855352785772129962982294704526152136881477886550943553293232268872382519337713541316146241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9877426209115445791319801385217594045532855796318098531740516473505667920910939124801 : Int) * 4410855352785772129962982294704526152136881477886550943553293232268872382519337713541316146241 = (9877426209115445791319801385217594045532855796318098531740516473505667920910939124801 : Int) * 4410855352785772129962982294704526152136881477886550943553293232268872382519337713541316146241 := rfl
  have hBridge19 : (q11EdgeS003G015082E2LogP3 * (q11EdgeS003G015082E2LogY ^ 2)) = q11EdgeS003G015082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E2LogY ^ 2) 3 q11EdgeS003G015082E2LogP3 q11EdgeS003G015082E2LogP4 q11EdgeS003G015082E2LogP3_exact hBridge19
theorem q11EdgeS003G015082E2LogP5_exact : (q11EdgeS003G015082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082E2LogP5 := by
  have hBridge1 : q11EdgeS003G015082E2LogP5 = N3.frac (17510749786240692744571015104371624607461875746123421826401306638275151043681588019318526418878555950775249) (1136720049056064556345374825744632281370711742647527115475645799093976514472625642432459688517740038556552245640526801) := rfl
  have hBridge2 : q11EdgeS003G015082E2LogP4 = N3.frac (9877426209115445791319801385217594045532855796318098531740516473505667920910939124801) (4410855352785772129962982294704526152136881477886550943553293232268872382519337713541316146241) := rfl
  have hBridge3 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt4 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge8 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge10 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge9.trans hBridge8
  have hInt11 : (4410855352785772129962982294704526152136881477886550943553293232268872382519337713541316146241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1136720049056064556345374825744632281370711742647527115475645799093976514472625642432459688517740038556552245640526801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9877426209115445791319801385217594045532855796318098531740516473505667920910939124801 : Int) * (1772804920585565660049 : Int) * (1136720049056064556345374825744632281370711742647527115475645799093976514472625642432459688517740038556552245640526801 : Int) = (17510749786240692744571015104371624607461875746123421826401306638275151043681588019318526418878555950775249 : Int) * 4410855352785772129962982294704526152136881477886550943553293232268872382519337713541316146241 * 257709663577642408502161 := rfl
  have hBridge15 : (q11EdgeS003G015082E2LogP4 * (q11EdgeS003G015082E2LogY ^ 2)) = N3.frac (17510749786240692744571015104371624607461875746123421826401306638275151043681588019318526418878555950775249) (1136720049056064556345374825744632281370711742647527115475645799093976514472625642432459688517740038556552245640526801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1136720049056064556345374825744632281370711742647527115475645799093976514472625642432459688517740038556552245640526801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1136720049056064556345374825744632281370711742647527115475645799093976514472625642432459688517740038556552245640526801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17510749786240692744571015104371624607461875746123421826401306638275151043681588019318526418878555950775249 : Int) * 1136720049056064556345374825744632281370711742647527115475645799093976514472625642432459688517740038556552245640526801 = (17510749786240692744571015104371624607461875746123421826401306638275151043681588019318526418878555950775249 : Int) * 1136720049056064556345374825744632281370711742647527115475645799093976514472625642432459688517740038556552245640526801 := rfl
  have hBridge19 : (q11EdgeS003G015082E2LogP4 * (q11EdgeS003G015082E2LogY ^ 2)) = q11EdgeS003G015082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E2LogY ^ 2) 4 q11EdgeS003G015082E2LogP4 q11EdgeS003G015082E2LogP5 q11EdgeS003G015082E2LogP4_exact hBridge19
theorem q11EdgeS003G015082E2LogP6_exact : (q11EdgeS003G015082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082E2LogP6 := by
  have hBridge1 : q11EdgeS003G015082E2LogP6 = N3.frac (31043143384190142158316715771782061433446801023811136942962008157557982299979488261829519002058628357674305111112765433937327201) (292943741424199571851450791836169336975626853224098703454782601220145361452749559270672353250312911925859781901489919879376298941269386916961) := rfl
  have hBridge2 : q11EdgeS003G015082E2LogP5 = N3.frac (17510749786240692744571015104371624607461875746123421826401306638275151043681588019318526418878555950775249) (1136720049056064556345374825744632281370711742647527115475645799093976514472625642432459688517740038556552245640526801) := rfl
  have hBridge3 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hInt4 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge8 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge10 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge9.trans hBridge8
  have hInt11 : (1136720049056064556345374825744632281370711742647527115475645799093976514472625642432459688517740038556552245640526801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (292943741424199571851450791836169336975626853224098703454782601220145361452749559270672353250312911925859781901489919879376298941269386916961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17510749786240692744571015104371624607461875746123421826401306638275151043681588019318526418878555950775249 : Int) * (1772804920585565660049 : Int) * (292943741424199571851450791836169336975626853224098703454782601220145361452749559270672353250312911925859781901489919879376298941269386916961 : Int) = (31043143384190142158316715771782061433446801023811136942962008157557982299979488261829519002058628357674305111112765433937327201 : Int) * 1136720049056064556345374825744632281370711742647527115475645799093976514472625642432459688517740038556552245640526801 * 257709663577642408502161 := rfl
  have hBridge15 : (q11EdgeS003G015082E2LogP5 * (q11EdgeS003G015082E2LogY ^ 2)) = N3.frac (31043143384190142158316715771782061433446801023811136942962008157557982299979488261829519002058628357674305111112765433937327201) (292943741424199571851450791836169336975626853224098703454782601220145361452749559270672353250312911925859781901489919879376298941269386916961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (292943741424199571851450791836169336975626853224098703454782601220145361452749559270672353250312911925859781901489919879376298941269386916961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (292943741424199571851450791836169336975626853224098703454782601220145361452749559270672353250312911925859781901489919879376298941269386916961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31043143384190142158316715771782061433446801023811136942962008157557982299979488261829519002058628357674305111112765433937327201 : Int) * 292943741424199571851450791836169336975626853224098703454782601220145361452749559270672353250312911925859781901489919879376298941269386916961 = (31043143384190142158316715771782061433446801023811136942962008157557982299979488261829519002058628357674305111112765433937327201 : Int) * 292943741424199571851450791836169336975626853224098703454782601220145361452749559270672353250312911925859781901489919879376298941269386916961 := rfl
  have hBridge19 : (q11EdgeS003G015082E2LogP5 * (q11EdgeS003G015082E2LogY ^ 2)) = q11EdgeS003G015082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E2LogY ^ 2) 5 q11EdgeS003G015082E2LogP5 q11EdgeS003G015082E2LogP6 q11EdgeS003G015082E2LogP5_exact hBridge19
def q11EdgeS003G015082E2LogPositive : QI := ⟨((-53345442829 : Rat) / 34359738368), ((-853527085263 : Rat) / 549755813888)⟩
theorem q11EdgeS003G015082E2LogPositive_exact : logPos q11EdgeS003G015082E2LogArgument q11EdgeS003G015082E2LogK = q11EdgeS003G015082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082E2LogArgument q11EdgeS003G015082E2LogK q11EdgeS003G015082E2LogDown q11EdgeS003G015082E2LogUp q11EdgeS003G015082E2LogY q11EdgeS003G015082E2LogH0 q11EdgeS003G015082E2LogP6 q11EdgeS003G015082E2LogPositive
    q11EdgeS003G015082E2LogDown_exact q11EdgeS003G015082E2LogUp_exact q11EdgeS003G015082E2LogY_exact q11EdgeS003G015082E2LogH0_exact q11EdgeS003G015082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E2LogDown = N3.frac (232773216937) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G015082E2LogUp = N3.frac (931092867749) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G015082E2LogY = N3.frac (-42104690007) (507651123881) := rfl
  have hBridge7 : q11EdgeS003G015082E2LogH0 = N3.frac (438644894843045570545698136030699314897043593508115088500164271821421981218948239834963578705278390182689590640961269452) (437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385) := rfl
  have hBridge8 : q11EdgeS003G015082E2LogP6 = N3.frac (31043143384190142158316715771782061433446801023811136942962008157557982299979488261829519002058628357674305111112765433937327201) (292943741424199571851450791836169336975626853224098703454782601220145361452749559270672353250312911925859781901489919879376298941269386916961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (232773216937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232773216936 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (507651123881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507651123880 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-42104690007 : Int) * 1 < (0 : Int) * 507651123881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42104690006 rfl
  have hBridge16 : q11EdgeS003G015082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G015082E2LogY) = N3.frac (42104690007) (507651123881) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-42104690007) (507651123881))
  have hInt18 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-42104690007 : Int) * (438644894843045570545698136030699314897043593508115088500164271821421981218948239834963578705278390182689590640961269452 : Int) * (222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185 : Int) = (-18469007320519546667601069844970312089167297625424503440178787233617857781159591632829430321521093033278137311443402686769658766164 : Int) * 507651123881 * 437637218886584854192969307911683428327724020919297939458123632651180958071960872336496980079329914844272614571602818385 := rfl
  have hBridge22 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogH0) = N3.frac (-18469007320519546667601069844970312089167297625424503440178787233617857781159591632829430321521093033278137311443402686769658766164) (222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18469007320519546667601069844970312089167297625424503440178787233617857781159591632829430321521093033278137311443402686769658766164 : Int) * (222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185 : Int) = (-36938014641039093335202139689940624178334595250849006880357574467235715562319183265658860643042186066556274622886805373539317532328 : Int) * 1 * 222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogH0)) = N3.frac (-36938014641039093335202139689940624178334595250849006880357574467235715562319183265658860643042186066556274622886805373539317532328) (222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (292943741424199571851450791836169336975626853224098703454782601220145361452749559270672353250312911925859781901489919879376298941269386916961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148713219567899968221228006455998743541507581543697135162095324973931434639677288641384242810036393054088486429508901055158022110849634681175089271045641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42104690007 : Int) * (31043143384190142158316715771782061433446801023811136942962008157557982299979488261829519002058628357674305111112765433937327201 : Int) * (148713219567899968221228006455998743541507581543697135162095324973931434639677288641384242810036393054088486429508901055158022110849634681175089271045641 : Int) = (1307061929034178840321187234497211454618707618633378146697640993852184058869029235722827148263594541839496136172538679416435999264233980407 : Int) * 507651123881 * 292943741424199571851450791836169336975626853224098703454782601220145361452749559270672353250312911925859781901489919879376298941269386916961 := rfl
  have hBridge32 : ((-q11EdgeS003G015082E2LogY) * q11EdgeS003G015082E2LogP6) = N3.frac (1307061929034178840321187234497211454618707618633378146697640993852184058869029235722827148263594541839496136172538679416435999264233980407) (148713219567899968221228006455998743541507581543697135162095324973931434639677288641384242810036393054088486429508901055158022110849634681175089271045641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (507651123881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-42104690007 : Int) * (-42104690007 : Int) * (257709663577642408502161 : Int) = (1772804920585565660049 : Int) * 507651123881 * 507651123881 := rfl
  have hBridge37 : (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) = N3.frac (1772804920585565660049) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G015082E2LogY ^ 2) = (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogY) := pow_two q11EdgeS003G015082E2LogY
  have hBridge39 : (q11EdgeS003G015082E2LogY ^ 2) = N3.frac (1772804920585565660049) (257709663577642408502161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 257709663577642408502161 - (1772804920585565660049 : Int) * 1) * (257709663577642408502161 : Int) = (255936858657056842842112 : Int) * 1 * 257709663577642408502161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G015082E2LogY ^ 2)) = N3.frac (255936858657056842842112) (257709663577642408502161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (148713219567899968221228006455998743541507581543697135162095324973931434639677288641384242810036393054088486429508901055158022110849634681175089271045641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (257709663577642408502161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (147690209705770115482168803753542400826829332969575236312316625858712373714050427254414712448473100349930584674981254464106008242245750885799851586486272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (255936858657056842842112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1307061929034178840321187234497211454618707618633378146697640993852184058869029235722827148263594541839496136172538679416435999264233980407 : Int) * 257709663577642408502161 * (147690209705770115482168803753542400826829332969575236312316625858712373714050427254414712448473100349930584674981254464106008242245750885799851586486272 : Int) = (1307061929034178840321187234497211454618707618633378146697640993852184058869029235722827148263594541839496136172538679416435999264233980407 : Int) * 148713219567899968221228006455998743541507581543697135162095324973931434639677288641384242810036393054088486429508901055158022110849634681175089271045641 * (255936858657056842842112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G015082E2LogY) * q11EdgeS003G015082E2LogP6) / ((1 : Rat) - (q11EdgeS003G015082E2LogY ^ 2))) = N3.frac (1307061929034178840321187234497211454618707618633378146697640993852184058869029235722827148263594541839496136172538679416435999264233980407) (147690209705770115482168803753542400826829332969575236312316625858712373714050427254414712448473100349930584674981254464106008242245750885799851586486272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (147690209705770115482168803753542400826829332969575236312316625858712373714050427254414712448473100349930584674981254464106008242245750885799851586486272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (73845104852885057741084401876771200413414666484787618156158312929356186857025213627207356224236550174965292337490627232053004121122875442899925793243136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1307061929034178840321187234497211454618707618633378146697640993852184058869029235722827148263594541839496136172538679416435999264233980407 : Int) * (73845104852885057741084401876771200413414666484787618156158312929356186857025213627207356224236550174965292337490627232053004121122875442899925793243136 : Int) = (1307061929034178840321187234497211454618707618633378146697640993852184058869029235722827148263594541839496136172538679416435999264233980407 : Int) * 1 * 147690209705770115482168803753542400826829332969575236312316625858712373714050427254414712448473100349930584674981254464106008242245750885799851586486272 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G015082E2LogY) * q11EdgeS003G015082E2LogP6) / ((1 : Rat) - (q11EdgeS003G015082E2LogY ^ 2)))) = N3.frac (1307061929034178840321187234497211454618707618633378146697640993852184058869029235722827148263594541839496136172538679416435999264233980407) (73845104852885057741084401876771200413414666484787618156158312929356186857025213627207356224236550174965292337490627232053004121122875442899925793243136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G015082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G015082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G015082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G015082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((931092867749 : Int) * 274877906944 - (232773216937 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G015082E2LogUp - q11EdgeS003G015082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (931092867748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (232773216937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (931092867748 : Int) = (1 : Int) * 1099511627776 * (232773216937 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G015082E2LogUp - q11EdgeS003G015082E2LogDown) / q11EdgeS003G015082E2LogDown) = N3.frac (1) (931092867748) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (73845104852885057741084401876771200413414666484787618156158312929356186857025213627207356224236550174965292337490627232053004121122875442899925793243136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-36938014641039093335202139689940624178334595250849006880357574467235715562319183265658860643042186066556274622886805373539317532328 : Int) * 73845104852885057741084401876771200413414666484787618156158312929356186857025213627207356224236550174965292337490627232053004121122875442899925793243136 - (1307061929034178840321187234497211454618707618633378146697640993852184058869029235722827148263594541839496136172538679416435999264233980407 : Int) * 222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185) * (28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360 : Int) = (-4726899716128462560981294197796711587970670391362362970591098091172634381110175313302368450760186660937928639232704640432302460453160094246021907062355063 : Int) * 222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185 * 73845104852885057741084401876771200413414666484787618156158312929356186857025213627207356224236550174965292337490627232053004121122875442899925793243136 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082E2LogY) * q11EdgeS003G015082E2LogP6) / ((1 : Rat) - (q11EdgeS003G015082E2LogY ^ 2))))) = N3.frac (-4726899716128462560981294197796711587970670391362362970591098091172634381110175313302368450760186660937928639232704640432302460453160094246021907062355063) (28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G015082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2711330925785135958701848480468455520550217303909610079776854560642445749278517460486872877724749738441623454087628506120720537818175034095427649536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4726899716128462560981294197796711587970670391362362970591098091172634381110175313302368450760186660937928639232704640432302460453160094246021907062355063 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360) * (2711330925785135958701848480468455520550217303909610079776854560642445749278517460486872877724749738441623454087628506120720537818175034095427649536000000000000000000000 : Int) = (-4209495059095877490793529362836719119914766956886125641144727604866725634624441532510524409220844227405094812350326559317325307550051429826476509143722630256910333494471 : Int) * 28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082E2LogY) * q11EdgeS003G015082E2LogP6) / ((1 : Rat) - (q11EdgeS003G015082E2LogY ^ 2))))) + ((q11EdgeS003G015082E2LogK : Rat) * L2.hi)) = N3.frac (-4209495059095877490793529362836719119914766956886125641144727604866725634624441532510524409220844227405094812350326559317325307550051429826476509143722630256910333494471) (2711330925785135958701848480468455520550217303909610079776854560642445749278517460486872877724749738441623454087628506120720537818175034095427649536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (73845104852885057741084401876771200413414666484787618156158312929356186857025213627207356224236550174965292337490627232053004121122875442899925793243136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-36938014641039093335202139689940624178334595250849006880357574467235715562319183265658860643042186066556274622886805373539317532328 : Int) * 73845104852885057741084401876771200413414666484787618156158312929356186857025213627207356224236550174965292337490627232053004121122875442899925793243136 + (1307061929034178840321187234497211454618707618633378146697640993852184058869029235722827148263594541839496136172538679416435999264233980407 : Int) * 222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185) * (28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360 : Int) = (-4726899716127456123295937880089664273800107538542306565724750389999677197544909131577039298248680084033765671435488228407449605670009438526588446897441673 : Int) * 222167026019930000704933384409904837481252211610481953767403958250818401007137275715079854351834299808079017883224508100692379352185 * 73845104852885057741084401876771200413414666484787618156158312929356186857025213627207356224236550174965292337490627232053004121122875442899925793243136 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082E2LogY) * q11EdgeS003G015082E2LogP6) / ((1 : Rat) - (q11EdgeS003G015082E2LogY ^ 2))))) = N3.frac (-4726899716127456123295937880089664273800107538542306565724750389999677197544909131577039298248680084033765671435488228407449605670009438526588446897441673) (28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (931092867748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4726899716127456123295937880089664273800107538542306565724750389999677197544909131577039298248680084033765671435488228407449605670009438526588446897441673 : Int) * 931092867748 + (1 : Int) * 28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360) * (28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360 : Int) = (-4726899716096921719743772107378082007179335137407773021340920262568343309816646270855097920271758388402739380386311957738897656571828291509818519180905353 : Int) * 28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360 * 931092867748 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082E2LogY) * q11EdgeS003G015082E2LogP6) / ((1 : Rat) - (q11EdgeS003G015082E2LogY ^ 2))))) + ((q11EdgeS003G015082E2LogUp - q11EdgeS003G015082E2LogDown) / q11EdgeS003G015082E2LogDown)) = N3.frac (-4726899716096921719743772107378082007179335137407773021340920262568343309816646270855097920271758388402739380386311957738897656571828291509818519180905353) (28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G015082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2711330925785135958701848480468455520550217303909610079776854560642445749278517460486872877724749738441623454087628506120720537818175034095427649536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4726899716096921719743772107378082007179335137407773021340920262568343309816646270855097920271758388402739380386311957738897656571828291509818519180905353 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360) * (2711330925785135958701848480468455520550217303909610079776854560642445749278517460486872877724749738441623454087628506120720537818175034095427649536000000000000000000000 : Int) = (-4209495059092869521767499506998386841162252094501357748920558148213361687969762144139736331449815929310522847787046947126303571502192277442206394144455593428770747726649 : Int) * 28430365368360747230317494722556912159164646596643232990120950477802131939954707246474832146331071817361637549933891484340406586632307045516471430398607360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082E2LogY) * q11EdgeS003G015082E2LogP6) / ((1 : Rat) - (q11EdgeS003G015082E2LogY ^ 2))))) + ((q11EdgeS003G015082E2LogUp - q11EdgeS003G015082E2LogDown) / q11EdgeS003G015082E2LogDown)) + ((q11EdgeS003G015082E2LogK : Rat) * L2.lo)) = N3.frac (-4209495059092869521767499506998386841162252094501357748920558148213361687969762144139736331449815929310522847787046947126303571502192277442206394144455593428770747726649) (2711330925785135958701848480468455520550217303909610079776854560642445749278517460486872877724749738441623454087628506120720537818175034095427649536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2711330925785135958701848480468455520550217303909610079776854560642445749278517460486872877724749738441623454087628506120720537818175034095427649536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1707054170528 : Int) * 2711330925785135958701848480468455520550217303909610079776854560642445749278517460486872877724749738441623454087628506120720537818175034095427649536000000000000000000000 ≤ (-4209495059095877490793529362836719119914766956886125641144727604866725634624441532510524409220844227405094812350326559317325307550051429826476509143722630256910333494471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1522016380018097825763387061326102750009910256295280523248861258772742115397078283211852308741575084346146942356600496021967509462941284872546948984330147019176493973504 rfl
  have hInt115 : (-4209495059095877490793529362836719119914766956886125641144727604866725634624441532510524409220844227405094812350326559317325307550051429826476509143722630256910333494471 : Int) * 1099511627776 < ((-1707054170528 : Int)+1) * 2711330925785135958701848480468455520550217303909610079776854560642445749278517460486872877724749738441623454087628506120720537818175034095427649536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189314545767038132938461419142352770540307047614329556527993301869703633881439177275020568983174654095476511731028010098753028355233749222880700551669852980823506026495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082E2LogY) * q11EdgeS003G015082E2LogP6) / ((1 : Rat) - (q11EdgeS003G015082E2LogY ^ 2))))) + ((q11EdgeS003G015082E2LogK : Rat) * L2.hi))) = N3.frac (-1707054170528) 1099511627776 := root129_rdn_cert (-1707054170528 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2711330925785135958701848480468455520550217303909610079776854560642445749278517460486872877724749738441623454087628506120720537818175034095427649536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1707054170526 : Int)-1) * 2711330925785135958701848480468455520550217303909610079776854560642445749278517460486872877724749738441623454087628506120720537818175034095427649536000000000000000000000 < (-4209495059092869521767499506998386841162252094501357748920558148213361687969762144139736331449815929310522847787046947126303571502192277442206394144455593428770747726649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2117982374342837974640879489198642223768471359722762818073673070568460441079844860682385282338605292850278845453294844480280649653231851291932009256226056339506516197375 rfl
  have hInt119 : (-4209495059092869521767499506998386841162252094501357748920558148213361687969762144139736331449815929310522847787046947126303571502192277442206394144455593428770747726649 : Int) * 1099511627776 ≤ (-1707054170526 : Int) * 2711330925785135958701848480468455520550217303909610079776854560642445749278517460486872877724749738441623454087628506120720537818175034095427649536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593348551442297984060968991269813296781745944186847261703181490073985308198672599804487595386144445591344608634333661640439888164943182803495640279773943660493483802624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082E2LogY) * q11EdgeS003G015082E2LogP6) / ((1 : Rat) - (q11EdgeS003G015082E2LogY ^ 2))))) + ((q11EdgeS003G015082E2LogUp - q11EdgeS003G015082E2LogDown) / q11EdgeS003G015082E2LogDown)) + ((q11EdgeS003G015082E2LogK : Rat) * L2.lo))) = N3.frac (-1707054170526) 1099511627776 := root129_rup_cert (-1707054170526 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G015082E2LogPositive.lo = N3.frac (-53345442829) (34359738368) := rfl
  have hBridge122 : q11EdgeS003G015082E2LogPositive.hi = N3.frac (-853527085263) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1707054170528 : Int) * 34359738368 = (-53345442829 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082E2LogY) * q11EdgeS003G015082E2LogP6) / ((1 : Rat) - (q11EdgeS003G015082E2LogY ^ 2))))) + ((q11EdgeS003G015082E2LogK : Rat) * L2.hi))) = q11EdgeS003G015082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1707054170526 : Int) * 549755813888 = (-853527085263 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G015082E2LogY * q11EdgeS003G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082E2LogY) * q11EdgeS003G015082E2LogP6) / ((1 : Rat) - (q11EdgeS003G015082E2LogY ^ 2))))) + ((q11EdgeS003G015082E2LogUp - q11EdgeS003G015082E2LogDown) / q11EdgeS003G015082E2LogDown)) + ((q11EdgeS003G015082E2LogK : Rat) * L2.lo))) = q11EdgeS003G015082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G015082E2LogValue : QI := ⟨((-53345442829 : Rat) / 34359738368), ((-853527085263 : Rat) / 549755813888)⟩
theorem q11EdgeS003G015082E2LogValue_exact : logI q11EdgeS003G015082E2LogArgument = q11EdgeS003G015082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082E2LogArgument q11EdgeS003G015082E2LogK q11EdgeS003G015082E2LogPositive q11EdgeS003G015082E2LogValue q11EdgeS003G015082E2LogK_exact q11EdgeS003G015082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E2LogArgument = N3.frac (5450801330440254182069825220786310762398161) (25747031906735761170500941393434354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt7 : (0 : Int) * 25747031906735761170500941393434354025000000 < (5450801330440254182069825220786310762398161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5450801330440254182069825220786310762398160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082E2LogPositive.lo = N3.frac (-53345442829) (34359738368) := rfl
  have hBridge10 : q11EdgeS003G015082E2LogPositive.hi = N3.frac (-853527085263) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G015082E2LogValue.lo = N3.frac (-53345442829) (34359738368) := rfl
  have hBridge12 : q11EdgeS003G015082E2LogValue.hi = N3.frac (-853527085263) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-53345442829 : Int) * 34359738368 = (-53345442829 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS003G015082E2LogPositive.lo = q11EdgeS003G015082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-853527085263 : Int) * 549755813888 = (-853527085263 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G015082E2LogPositive.hi = q11EdgeS003G015082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082E2AtanMagnitude : Rat := ((1872555533058833031881 : Rat) / 1394394888850000000000)
def q11EdgeS003G015082E2AtanReduced : Rat := ((1394394888850000000000 : Rat) / 1872555533058833031881)
def q11EdgeS003G015082E2AtanRatio : Rat := ((-40087043776499095643 : Rat) / 11673406798785332127524)
def q11EdgeS003G015082E2AtanDown : Rat := ((-3775776131 : Rat) / 1099511627776)
def q11EdgeS003G015082E2AtanUp : Rat := ((-1887888065 : Rat) / 549755813888)
def q11EdgeS003G015082E2AtanIndex : Nat := 3
theorem q11EdgeS003G015082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082E2AtanArgument = q11EdgeS003G015082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082E2AtanArgument = N3.frac (1872555533058833031881) (1394394888850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (0 : Int) * 1394394888850000000000 ≤ (1872555533058833031881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1872555533058833031881 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082E2AtanMagnitude = N3.frac (1872555533058833031881) (1394394888850000000000) := rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1872555533058833031881 : Int) * 1394394888850000000000 = (1872555533058833031881 : Int) * 1394394888850000000000 := rfl
  have hBridge11 : q11EdgeS003G015082E2AtanArgument = q11EdgeS003G015082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082E2AtanMagnitude = q11EdgeS003G015082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G015082E2AtanMagnitude = N3.frac (1872555533058833031881) (1394394888850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (1 : Int) * 1394394888850000000000 < (1872555533058833031881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478160644208833031880 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1872555533058833031881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1872555533058833031881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1394394888850000000000 * (1872555533058833031881 : Int) = (1394394888850000000000 : Int) * 1 * (1872555533058833031881 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082E2AtanMagnitude) = N3.frac (1394394888850000000000) (1872555533058833031881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082E2AtanReduced = N3.frac (1394394888850000000000) (1872555533058833031881) := rfl
  have hInt14 : (1872555533058833031881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1872555533058833031881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1394394888850000000000 : Int) * 1872555533058833031881 = (1394394888850000000000 : Int) * 1872555533058833031881 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082E2AtanMagnitude) = q11EdgeS003G015082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082E2AtanIndex_exact : atIdx q11EdgeS003G015082E2AtanReduced = q11EdgeS003G015082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G015082E2AtanReduced = N3.frac (1394394888850000000000) (1872555533058833031881) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1872555533058833031881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1872555533058833031880 rfl
  have hInt12 : (1 : Int) * 1872555533058833031881 ≤ (1394394888850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9282603577741166968119 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G015082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1872555533058833031881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1872555533058833031880 rfl
  have hInt24 : (3 : Int) * 1872555533058833031881 ≤ (1394394888850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5537492511623500904357 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G015082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1872555533058833031881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1872555533058833031880 rfl
  have hInt36 : (5 : Int) * 1872555533058833031881 ≤ (1394394888850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1792381445505834840595 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G015082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G015082E2AtanIndex]
theorem q11EdgeS003G015082E2AtanRatio_exact : (q11EdgeS003G015082E2AtanReduced - (q11EdgeS003G015082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082E2AtanReduced * ((q11EdgeS003G015082E2AtanIndex : Rat) / 4)) = q11EdgeS003G015082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G015082E2AtanReduced = N3.frac (1394394888850000000000) (1872555533058833031881) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G015082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G015082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G015082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1872555533058833031881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7490222132235332127524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1394394888850000000000 : Int) * 4 - (3 : Int) * 1872555533058833031881) * (7490222132235332127524 : Int) = (-40087043776499095643 : Int) * 1872555533058833031881 * 4 := rfl
  have hBridge16 : (q11EdgeS003G015082E2AtanReduced - ((q11EdgeS003G015082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-40087043776499095643) (7490222132235332127524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1872555533058833031881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1872555533058833031881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394394888850000000000 : Int) * (3 : Int) * (1872555533058833031881 : Int) = (1045796166637500000000 : Int) * 1872555533058833031881 * 4 := rfl
  have hBridge22 : (q11EdgeS003G015082E2AtanReduced * ((q11EdgeS003G015082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1045796166637500000000) (1872555533058833031881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1872555533058833031881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1872555533058833031881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1872555533058833031881 + (1045796166637500000000 : Int) * 1) * (1872555533058833031881 : Int) = (2918351699696333031881 : Int) * 1 * 1872555533058833031881 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082E2AtanReduced * ((q11EdgeS003G015082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2918351699696333031881) (1872555533058833031881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7490222132235332127524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1872555533058833031881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11673406798785332127524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2918351699696333031881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-40087043776499095643 : Int) * 1872555533058833031881 * (11673406798785332127524 : Int) = (-40087043776499095643 : Int) * 7490222132235332127524 * (2918351699696333031881 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082E2AtanReduced - ((q11EdgeS003G015082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082E2AtanReduced * ((q11EdgeS003G015082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-40087043776499095643) (11673406798785332127524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082E2AtanRatio = N3.frac (-40087043776499095643) (11673406798785332127524) := rfl
  have hInt35 : (11673406798785332127524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11673406798785332127524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-40087043776499095643 : Int) * 11673406798785332127524 = (-40087043776499095643 : Int) * 11673406798785332127524 := rfl
  have hBridge38 : ((q11EdgeS003G015082E2AtanReduced - ((q11EdgeS003G015082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082E2AtanReduced * ((q11EdgeS003G015082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082E2AtanDown_exact : rdn q11EdgeS003G015082E2AtanRatio = q11EdgeS003G015082E2AtanDown := by
  have hBridge1 : q11EdgeS003G015082E2AtanRatio = N3.frac (-40087043776499095643) (11673406798785332127524) := rfl
  have hInt2 : 0 < (11673406798785332127524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-3775776131 : Int) * 11673406798785332127524 ≤ (-40087043776499095643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2880485854985727949676 rfl
  have hInt4 : (-40087043776499095643 : Int) * 1099511627776 < ((-3775776131 : Int)+1) * 11673406798785332127524 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8792920943799604177847 rfl
  have hBridge5 : (rdn q11EdgeS003G015082E2AtanRatio) = N3.frac (-3775776131) 1099511627776 := root129_rdn_cert (-3775776131 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-3775776131 : Int) * 1099511627776 = (-3775776131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082E2AtanRatio) = q11EdgeS003G015082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082E2AtanUp_exact : rup q11EdgeS003G015082E2AtanRatio = q11EdgeS003G015082E2AtanUp := by
  have hBridge1 : q11EdgeS003G015082E2AtanRatio = N3.frac (-40087043776499095643) (11673406798785332127524) := rfl
  have hInt2 : 0 < (11673406798785332127524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-3775776130 : Int)-1) * 11673406798785332127524 < (-40087043776499095643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2880485854985727949675 rfl
  have hInt4 : (-40087043776499095643 : Int) * 1099511627776 ≤ (-3775776130 : Int) * 11673406798785332127524 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8792920943799604177848 rfl
  have hBridge5 : (rup q11EdgeS003G015082E2AtanRatio) = N3.frac (-3775776130) 1099511627776 := root129_rup_cert (-3775776130 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082E2AtanUp = N3.frac (-1887888065) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-3775776130 : Int) * 549755813888 = (-1887888065 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082E2AtanRatio) = q11EdgeS003G015082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082E2AtanH0 : Rat := ((8947460656143487496507501579832539992979120721152712696099774251630678640559930246259513048978961607271214071407262924179213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G015082E2AtanH1 : Rat := ((2467047570638335794209625824263385309184726248983244537028553336047775576729028169480538692443444507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G015082E2AtanH2 : Rat := ((1224414702227030794522922433291713932070982520512598220481257729104015760893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G015082E2AtanH3 : Rat := ((144687335011000900930207791011741181413403677409775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G015082E2AtanH4 : Rat := ((13298055707392398057805487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G015082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082E2AtanP1 : Rat := ((14256485391429329161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G015082E2AtanP2 : Rat := ((203247375716037872704637897430484963921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G015082E2AtanP3 : Rat := ((2897593242742042121908006156795172315497532743494318200281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G015082E2AtanP4 : Rat := ((41309495735456261568313841103913853497697924233233880744145932436064671694241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G015082E2AtanP5 : Rat := ((588928222479844364913577538932363890898275357500567262757648564883487262374496366973459937061801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G015082E2AtanP6 : Rat := ((8396046600384343039990584081933903629985457126328191551299968738717359577870873075849135870475609084695046828478961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G015082E2AtanH6_exact : hsum (-q11EdgeS003G015082E2AtanDown ^ 2) 6 0 = q11EdgeS003G015082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge8 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (-14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082E2AtanH5_exact : hsum (-q11EdgeS003G015082E2AtanDown ^ 2) 5 1 = q11EdgeS003G015082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge8 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (-14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14256485391429329161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH6)) = q11EdgeS003G015082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082E2AtanDown ^ 2) 5 0 q11EdgeS003G015082E2AtanH6 q11EdgeS003G015082E2AtanH5 q11EdgeS003G015082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_126577e9d6e5e643 : q11EdgeS003G015082E2AtanH4 = N3.frac (13298055707392398057805487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanH4_exact : hsum (-q11EdgeS003G015082E2AtanDown ^ 2) 4 2 = q11EdgeS003G015082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge8 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (-14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E2AtanH4 = N3.frac (13298055707392398057805487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_126577e9d6e5e643
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14256485391429329161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14256485391429329161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH5) = N3.frac (-14256485391429329161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14256485391429329161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298055707392398057805487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH5)) = N3.frac (13298055707392398057805487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298055707392398057805487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298055707392398057805487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH5)) = q11EdgeS003G015082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082E2AtanDown ^ 2) 4 1 q11EdgeS003G015082E2AtanH5 q11EdgeS003G015082E2AtanH4 q11EdgeS003G015082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_86010281bee62793 : q11EdgeS003G015082E2AtanH3 = N3.frac (144687335011000900930207791011741181413403677409775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanH3_exact : hsum (-q11EdgeS003G015082E2AtanDown ^ 2) 3 3 = q11EdgeS003G015082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge8 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (-14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E2AtanH3 = N3.frac (144687335011000900930207791011741181413403677409775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_86010281bee62793
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082E2AtanH4 = N3.frac (13298055707392398057805487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_126577e9d6e5e643
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14256485391429329161 : Int) * (13298055707392398057805487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-189583536926853136715346738691076076234906407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH4) = N3.frac (-189583536926853136715346738691076076234906407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-189583536926853136715346738691076076234906407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687335011000900930207791011741181413403677409775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH4)) = N3.frac (144687335011000900930207791011741181413403677409775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687335011000900930207791011741181413403677409775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687335011000900930207791011741181413403677409775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH4)) = q11EdgeS003G015082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082E2AtanDown ^ 2) 3 2 q11EdgeS003G015082E2AtanH4 q11EdgeS003G015082E2AtanH3 q11EdgeS003G015082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dd82aa65107f75d1 : q11EdgeS003G015082E2AtanH2 = N3.frac (1224414702227030794522922433291713932070982520512598220481257729104015760893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanH2_exact : hsum (-q11EdgeS003G015082E2AtanDown ^ 2) 2 4 = q11EdgeS003G015082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge8 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (-14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E2AtanH2 = N3.frac (1224414702227030794522922433291713932070982520512598220481257729104015760893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dd82aa65107f75d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082E2AtanH3 = N3.frac (144687335011000900930207791011741181413403677409775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_86010281bee62793
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14256485391429329161 : Int) * (144687335011000900930207791011741181413403677409775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2062732877909175660546944625719879492764004441143499403073678353948775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH3) = N3.frac (-2062732877909175660546944625719879492764004441143499403073678353948775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2062732877909175660546944625719879492764004441143499403073678353948775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224414702227030794522922433291713932070982520512598220481257729104015760893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH3)) = N3.frac (1224414702227030794522922433291713932070982520512598220481257729104015760893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224414702227030794522922433291713932070982520512598220481257729104015760893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224414702227030794522922433291713932070982520512598220481257729104015760893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH3)) = q11EdgeS003G015082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082E2AtanDown ^ 2) 2 3 q11EdgeS003G015082E2AtanH3 q11EdgeS003G015082E2AtanH2 q11EdgeS003G015082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_19689f9b8c918b68 : q11EdgeS003G015082E2AtanH1 = N3.frac (2467047570638335794209625824263385309184726248983244537028553336047775576729028169480538692443444507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanH1_exact : hsum (-q11EdgeS003G015082E2AtanDown ^ 2) 1 5 = q11EdgeS003G015082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge8 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (-14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E2AtanH1 = N3.frac (2467047570638335794209625824263385309184726248983244537028553336047775576729028169480538692443444507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19689f9b8c918b68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082E2AtanH2 = N3.frac (1224414702227030794522922433291713932070982520512598220481257729104015760893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dd82aa65107f75d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14256485391429329161 : Int) * (1224414702227030794522922433291713932070982520512598220481257729104015760893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17455850315350956624246362447383181397474338689412260279720986888206547611665795982517968300773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH2) = N3.frac (-17455850315350956624246362447383181397474338689412260279720986888206547611665795982517968300773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17455850315350956624246362447383181397474338689412260279720986888206547611665795982517968300773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467047570638335794209625824263385309184726248983244537028553336047775576729028169480538692443444507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH2)) = N3.frac (2467047570638335794209625824263385309184726248983244537028553336047775576729028169480538692443444507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467047570638335794209625824263385309184726248983244537028553336047775576729028169480538692443444507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467047570638335794209625824263385309184726248983244537028553336047775576729028169480538692443444507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH2)) = q11EdgeS003G015082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082E2AtanDown ^ 2) 1 4 q11EdgeS003G015082E2AtanH2 q11EdgeS003G015082E2AtanH1 q11EdgeS003G015082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_57cfd6629570786e : q11EdgeS003G015082E2AtanH0 = N3.frac (8947460656143487496507501579832539992979120721152712696099774251630678640559930246259513048978961607271214071407262924179213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanH0_exact : hsum (-q11EdgeS003G015082E2AtanDown ^ 2) 0 6 = q11EdgeS003G015082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge8 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (-14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E2AtanH0 = N3.frac (8947460656143487496507501579832539992979120721152712696099774251630678640559930246259513048978961607271214071407262924179213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57cfd6629570786e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082E2AtanH1 = N3.frac (2467047570638335794209625824263385309184726248983244537028553336047775576729028169480538692443444507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19689f9b8c918b68
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14256485391429329161 : Int) * (2467047570638335794209625824263385309184726248983244537028553336047775576729028169480538692443444507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35171427650766650258351157896151573309851000546775858460418782665369728424493132208100136715978654190419478307140368627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH1) = N3.frac (-35171427650766650258351157896151573309851000546775858460418782665369728424493132208100136715978654190419478307140368627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35171427650766650258351157896151573309851000546775858460418782665369728424493132208100136715978654190419478307140368627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947460656143487496507501579832539992979120721152712696099774251630678640559930246259513048978961607271214071407262924179213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH1)) = N3.frac (8947460656143487496507501579832539992979120721152712696099774251630678640559930246259513048978961607271214071407262924179213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947460656143487496507501579832539992979120721152712696099774251630678640559930246259513048978961607271214071407262924179213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947460656143487496507501579832539992979120721152712696099774251630678640559930246259513048978961607271214071407262924179213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082E2AtanDown ^ 2)) * q11EdgeS003G015082E2AtanH1)) = q11EdgeS003G015082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082E2AtanDown ^ 2) 0 5 q11EdgeS003G015082E2AtanH1 q11EdgeS003G015082E2AtanH0 q11EdgeS003G015082E2AtanH1_exact hBridge33
theorem q11EdgeS003G015082E2AtanP0_exact : (q11EdgeS003G015082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G015082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9ac973392707a011 : q11EdgeS003G015082E2AtanP1 = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanP1_exact : (q11EdgeS003G015082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G015082E2AtanP1 = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ac973392707a011
  have hBridge2 : q11EdgeS003G015082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge10 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14256485391429329161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E2AtanP0 * (q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14256485391429329161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14256485391429329161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082E2AtanP0 * (q11EdgeS003G015082E2AtanDown ^ 2)) = q11EdgeS003G015082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E2AtanDown ^ 2) 0 q11EdgeS003G015082E2AtanP0 q11EdgeS003G015082E2AtanP1 q11EdgeS003G015082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e57e0b300c01257b : q11EdgeS003G015082E2AtanP2 = N3.frac (203247375716037872704637897430484963921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanP2_exact : (q11EdgeS003G015082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G015082E2AtanP2 = N3.frac (203247375716037872704637897430484963921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e57e0b300c01257b
  have hBridge2 : q11EdgeS003G015082E2AtanP1 = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ac973392707a011
  have hBridge3 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge10 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14256485391429329161 : Int) * (14256485391429329161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (203247375716037872704637897430484963921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E2AtanP1 * (q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (203247375716037872704637897430484963921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203247375716037872704637897430484963921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (203247375716037872704637897430484963921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082E2AtanP1 * (q11EdgeS003G015082E2AtanDown ^ 2)) = q11EdgeS003G015082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E2AtanDown ^ 2) 1 q11EdgeS003G015082E2AtanP1 q11EdgeS003G015082E2AtanP2 q11EdgeS003G015082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b1c012cb79ba75c9 : q11EdgeS003G015082E2AtanP3 = N3.frac (2897593242742042121908006156795172315497532743494318200281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanP3_exact : (q11EdgeS003G015082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G015082E2AtanP3 = N3.frac (2897593242742042121908006156795172315497532743494318200281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1c012cb79ba75c9
  have hBridge2 : q11EdgeS003G015082E2AtanP2 = N3.frac (203247375716037872704637897430484963921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e57e0b300c01257b
  have hBridge3 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge10 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203247375716037872704637897430484963921 : Int) * (14256485391429329161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2897593242742042121908006156795172315497532743494318200281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E2AtanP2 * (q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (2897593242742042121908006156795172315497532743494318200281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2897593242742042121908006156795172315497532743494318200281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2897593242742042121908006156795172315497532743494318200281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082E2AtanP2 * (q11EdgeS003G015082E2AtanDown ^ 2)) = q11EdgeS003G015082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E2AtanDown ^ 2) 2 q11EdgeS003G015082E2AtanP2 q11EdgeS003G015082E2AtanP3 q11EdgeS003G015082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b77898893168af3f : q11EdgeS003G015082E2AtanP4 = N3.frac (41309495735456261568313841103913853497697924233233880744145932436064671694241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanP4_exact : (q11EdgeS003G015082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G015082E2AtanP4 = N3.frac (41309495735456261568313841103913853497697924233233880744145932436064671694241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b77898893168af3f
  have hBridge2 : q11EdgeS003G015082E2AtanP3 = N3.frac (2897593242742042121908006156795172315497532743494318200281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1c012cb79ba75c9
  have hBridge3 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge10 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2897593242742042121908006156795172315497532743494318200281 : Int) * (14256485391429329161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (41309495735456261568313841103913853497697924233233880744145932436064671694241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E2AtanP3 * (q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (41309495735456261568313841103913853497697924233233880744145932436064671694241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41309495735456261568313841103913853497697924233233880744145932436064671694241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (41309495735456261568313841103913853497697924233233880744145932436064671694241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082E2AtanP3 * (q11EdgeS003G015082E2AtanDown ^ 2)) = q11EdgeS003G015082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E2AtanDown ^ 2) 3 q11EdgeS003G015082E2AtanP3 q11EdgeS003G015082E2AtanP4 q11EdgeS003G015082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_77d46254849125a4 : q11EdgeS003G015082E2AtanP5 = N3.frac (588928222479844364913577538932363890898275357500567262757648564883487262374496366973459937061801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanP5_exact : (q11EdgeS003G015082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G015082E2AtanP5 = N3.frac (588928222479844364913577538932363890898275357500567262757648564883487262374496366973459937061801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77d46254849125a4
  have hBridge2 : q11EdgeS003G015082E2AtanP4 = N3.frac (41309495735456261568313841103913853497697924233233880744145932436064671694241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b77898893168af3f
  have hBridge3 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge10 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41309495735456261568313841103913853497697924233233880744145932436064671694241 : Int) * (14256485391429329161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (588928222479844364913577538932363890898275357500567262757648564883487262374496366973459937061801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E2AtanP4 * (q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (588928222479844364913577538932363890898275357500567262757648564883487262374496366973459937061801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (588928222479844364913577538932363890898275357500567262757648564883487262374496366973459937061801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (588928222479844364913577538932363890898275357500567262757648564883487262374496366973459937061801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082E2AtanP4 * (q11EdgeS003G015082E2AtanDown ^ 2)) = q11EdgeS003G015082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E2AtanDown ^ 2) 4 q11EdgeS003G015082E2AtanP4 q11EdgeS003G015082E2AtanP5 q11EdgeS003G015082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3f7d75cb21dd2881 : q11EdgeS003G015082E2AtanP6 = N3.frac (8396046600384343039990584081933903629985457126328191551299968738717359577870873075849135870475609084695046828478961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanP6_exact : (q11EdgeS003G015082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G015082E2AtanP6 = N3.frac (8396046600384343039990584081933903629985457126328191551299968738717359577870873075849135870475609084695046828478961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3f7d75cb21dd2881
  have hBridge2 : q11EdgeS003G015082E2AtanP5 = N3.frac (588928222479844364913577538932363890898275357500567262757648564883487262374496366973459937061801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77d46254849125a4
  have hBridge3 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3775776131 : Int) * (-3775776131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14256485391429329161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E2AtanDown ^ 2) = (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanDown) := pow_two q11EdgeS003G015082E2AtanDown
  have hBridge10 : (q11EdgeS003G015082E2AtanDown ^ 2) = N3.frac (14256485391429329161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (588928222479844364913577538932363890898275357500567262757648564883487262374496366973459937061801 : Int) * (14256485391429329161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8396046600384343039990584081933903629985457126328191551299968738717359577870873075849135870475609084695046828478961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E2AtanP5 * (q11EdgeS003G015082E2AtanDown ^ 2)) = N3.frac (8396046600384343039990584081933903629985457126328191551299968738717359577870873075849135870475609084695046828478961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8396046600384343039990584081933903629985457126328191551299968738717359577870873075849135870475609084695046828478961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8396046600384343039990584081933903629985457126328191551299968738717359577870873075849135870475609084695046828478961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082E2AtanP5 * (q11EdgeS003G015082E2AtanDown ^ 2)) = q11EdgeS003G015082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E2AtanDown ^ 2) 5 q11EdgeS003G015082E2AtanP5 q11EdgeS003G015082E2AtanP6 q11EdgeS003G015082E2AtanP5_exact hBridge19
def q11EdgeS003G015082E2AtanSeries : QI := ⟨((-530944393831173811649814215812243941417898509103136529973014650244061207460208169083218390065401221277389144608182401054166053864771997823205377826993281654379 : Rat) / (45045 * 2 ^ 520)), ((-530944393690554648200830345749440202166890263218406695525590714702805411533762932215372713319068095254677328054253739423749638789516773034195573099353645031829 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G015082E2AtanShifted : QI := ⟨((9437781319628065826257289209924741520886384808004660307249282352068983854548294389533837343339413406636011156292967773621502759705877246512626206422274704689094229711328607109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9437781319641476314729617040750842384968405387021540391590653391658744958370004216969078286589536128733087778880241015794210562597472119217527986045531698434213200444226045051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G015082E2AtanPositive : QI := ⟨((13723591658819020615243351587114556071961027426910386166297128935013872195814697435639527661110351222753589047117612078616018652862259976189575785933083245709271719287919967109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13723591658832431103789404357906997791310420070874065852544299295085638226357544692912713777789998227513024120359295497168157301097117820593782661216894943219434281783449126011 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G015082E2AtanValue : QI := ⟨((1023347635861 : Rat) / 1099511627776), ((1023347635863 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_203043c79f981b22 : q11EdgeS003G015082E2AtanSeries.lo = N3.frac (-530944393831173811649814215812243941417898509103136529973014650244061207460208169083218390065401221277389144608182401054166053864771997823205377826993281654379) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_701c6b879528cb1e : q11EdgeS003G015082E2AtanSeries.hi = N3.frac (-530944393690554648200830345749440202166890263218406695525590714702805411533762932215372713319068095254677328054253739423749638789516773034195573099353645031829) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanSeries_exact : atser q11EdgeS003G015082E2AtanRatio = q11EdgeS003G015082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082E2AtanRatio q11EdgeS003G015082E2AtanDown q11EdgeS003G015082E2AtanUp q11EdgeS003G015082E2AtanH0 q11EdgeS003G015082E2AtanP6 q11EdgeS003G015082E2AtanSeries
    q11EdgeS003G015082E2AtanDown_exact q11EdgeS003G015082E2AtanUp_exact q11EdgeS003G015082E2AtanH0_exact q11EdgeS003G015082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E2AtanDown = N3.frac (-3775776131) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082E2AtanUp = N3.frac (-1887888065) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G015082E2AtanH0 = N3.frac (8947460656143487496507501579832539992979120721152712696099774251630678640559930246259513048978961607271214071407262924179213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57cfd6629570786e
  have hBridge7 : q11EdgeS003G015082E2AtanP6 = N3.frac (8396046600384343039990584081933903629985457126328191551299968738717359577870873075849135870475609084695046828478961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3f7d75cb21dd2881
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3775776131 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3775776130 rfl
  have hBridge11 : q11EdgeS003G015082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-3775776131 : Int) * (8947460656143487496507501579832539992979120721152712696099774251630678640559930246259513048978961607271214071407262924179213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-33783608378528178600409970327576495482593471600295919403834184413795504238357713098851621402017797157900046134210872929157135211764903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanH0) = N3.frac (-33783608378528178600409970327576495482593471600295919403834184413795504238357713098851621402017797157900046134210872929157135211764903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G015082E2AtanDown) = N3.frac (3775776131) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3775776131) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3775776131 : Int) * (8396046600384343039990584081933903629985457126328191551299968738717359577870873075849135870475609084695046828478961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (31701592348494897876512425841314581645753344894713837331794283984695181849469078359921719776717712399678315228898111979479891 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G015082E2AtanDown) * q11EdgeS003G015082E2AtanP6) = N3.frac (31701592348494897876512425841314581645753344894713837331794283984695181849469078359921719776717712399678315228898111979479891) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31701592348494897876512425841314581645753344894713837331794283984695181849469078359921719776717712399678315228898111979479891 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (31701592348494897876512425841314581645753344894713837331794283984695181849469078359921719776717712399678315228898111979479891 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G015082E2AtanDown) * q11EdgeS003G015082E2AtanP6) / (13 : Rat)) = N3.frac (31701592348494897876512425841314581645753344894713837331794283984695181849469078359921719776717712399678315228898111979479891) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-33783608378528178600409970327576495482593471600295919403834184413795504238357713098851621402017797157900046134210872929157135211764903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (31701592348494897876512425841314581645753344894713837331794283984695181849469078359921719776717712399678315228898111979479891 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-530944393831173811649814215812243941417898509103136529973014650244061207460208169083218390065401221277389144608182401054166053864771997823205377826993281654379 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanH0) - (((-q11EdgeS003G015082E2AtanDown) * q11EdgeS003G015082E2AtanP6) / (13 : Rat))) = N3.frac (-530944393831173811649814215812243941417898509103136529973014650244061207460208169083218390065401221277389144608182401054166053864771997823205377826993281654379) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-33783608378528178600409970327576495482593471600295919403834184413795504238357713098851621402017797157900046134210872929157135211764903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (31701592348494897876512425841314581645753344894713837331794283984695181849469078359921719776717712399678315228898111979479891 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-530944393831173811649814215812024249382923439460852298861934340193256136780087802190509055677387283667172323895148143536113400117842227098669113910975486009749 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanH0) + (((-q11EdgeS003G015082E2AtanDown) * q11EdgeS003G015082E2AtanP6) / (13 : Rat))) = N3.frac (-530944393831173811649814215812024249382923439460852298861934340193256136780087802190509055677387283667172323895148143536113400117842227098669113910975486009749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1887888065 : Int) * 1099511627776 - (-3775776131 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G015082E2AtanUp - q11EdgeS003G015082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-530944393831173811649814215812024249382923439460852298861934340193256136780087802190509055677387283667172323895148143536113400117842227098669113910975486009749 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-530944393690554648200830345749440202166890263218406695525590714702805411533762932215372713319068095254677328054253739423749638789516773034195573099353645031829 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanH0) + (((-q11EdgeS003G015082E2AtanDown) * q11EdgeS003G015082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G015082E2AtanUp - q11EdgeS003G015082E2AtanDown)) = N3.frac (-530944393690554648200830345749440202166890263218406695525590714702805411533762932215372713319068095254677328054253739423749638789516773034195573099353645031829) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G015082E2AtanSeries.lo = N3.frac (-530944393831173811649814215812243941417898509103136529973014650244061207460208169083218390065401221277389144608182401054166053864771997823205377826993281654379) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_203043c79f981b22
  have hBridge53 : q11EdgeS003G015082E2AtanSeries.hi = N3.frac (-530944393690554648200830345749440202166890263218406695525590714702805411533762932215372713319068095254677328054253739423749638789516773034195573099353645031829) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_701c6b879528cb1e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-530944393831173811649814215812243941417898509103136529973014650244061207460208169083218390065401221277389144608182401054166053864771997823205377826993281654379 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-530944393831173811649814215812243941417898509103136529973014650244061207460208169083218390065401221277389144608182401054166053864771997823205377826993281654379 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanH0) - (((-q11EdgeS003G015082E2AtanDown) * q11EdgeS003G015082E2AtanP6) / (13 : Rat))) = q11EdgeS003G015082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-530944393690554648200830345749440202166890263218406695525590714702805411533762932215372713319068095254677328054253739423749638789516773034195573099353645031829 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-530944393690554648200830345749440202166890263218406695525590714702805411533762932215372713319068095254677328054253739423749638789516773034195573099353645031829 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G015082E2AtanDown * q11EdgeS003G015082E2AtanH0) + (((-q11EdgeS003G015082E2AtanDown) * q11EdgeS003G015082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G015082E2AtanUp - q11EdgeS003G015082E2AtanDown)) = q11EdgeS003G015082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3d07a39a6303435e : q11EdgeS003G015082E2AtanShifted.lo = N3.frac (9437781319628065826257289209924741520886384808004660307249282352068983854548294389533837343339413406636011156292967773621502759705877246512626206422274704689094229711328607109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaf18d48dd8351fb : q11EdgeS003G015082E2AtanShifted.hi = N3.frac (9437781319641476314729617040750842384968405387021540391590653391658744958370004216969078286589536128733087778880241015794210562597472119217527986045531698434213200444226045051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanShifted_exact : atanS q11EdgeS003G015082E2AtanReduced = q11EdgeS003G015082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082E2AtanReduced q11EdgeS003G015082E2AtanRatio q11EdgeS003G015082E2AtanIndex q11EdgeS003G015082E2AtanSeries q11EdgeS003G015082E2AtanShifted
    q11EdgeS003G015082E2AtanIndex_exact q11EdgeS003G015082E2AtanRatio_exact q11EdgeS003G015082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G015082E2AtanSeries.lo = N3.frac (-530944393831173811649814215812243941417898509103136529973014650244061207460208169083218390065401221277389144608182401054166053864771997823205377826993281654379) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_203043c79f981b22
  have hBridge9 : q11EdgeS003G015082E2AtanSeries.hi = N3.frac (-530944393690554648200830345749440202166890263218406695525590714702805411533762932215372713319068095254677328054253739423749638789516773034195573099353645031829) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_701c6b879528cb1e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-530944393831173811649814215812243941417898509103136529973014650244061207460208169083218390065401221277389144608182401054166053864771997823205377826993281654379 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9437781319628065826257289209924741520886384808004660307249282352068983854548294389533837343339413406636011156292967773621502759705877246512626206422274704689094229711328607109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G015082E2AtanSeries.lo) = N3.frac (9437781319628065826257289209924741520886384808004660307249282352068983854548294389533837343339413406636011156292967773621502759705877246512626206422274704689094229711328607109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-530944393690554648200830345749440202166890263218406695525590714702805411533762932215372713319068095254677328054253739423749638789516773034195573099353645031829 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9437781319641476314729617040750842384968405387021540391590653391658744958370004216969078286589536128733087778880241015794210562597472119217527986045531698434213200444226045051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G015082E2AtanSeries.hi) = N3.frac (9437781319641476314729617040750842384968405387021540391590653391658744958370004216969078286589536128733087778880241015794210562597472119217527986045531698434213200444226045051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G015082E2AtanShifted.lo = N3.frac (9437781319628065826257289209924741520886384808004660307249282352068983854548294389533837343339413406636011156292967773621502759705877246512626206422274704689094229711328607109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d07a39a6303435e
  have hBridge21 : q11EdgeS003G015082E2AtanShifted.hi = N3.frac (9437781319641476314729617040750842384968405387021540391590653391658744958370004216969078286589536128733087778880241015794210562597472119217527986045531698434213200444226045051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaf18d48dd8351fb
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9437781319628065826257289209924741520886384808004660307249282352068983854548294389533837343339413406636011156292967773621502759705877246512626206422274704689094229711328607109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9437781319628065826257289209924741520886384808004660307249282352068983854548294389533837343339413406636011156292967773621502759705877246512626206422274704689094229711328607109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G015082E2AtanSeries.lo) = q11EdgeS003G015082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9437781319641476314729617040750842384968405387021540391590653391658744958370004216969078286589536128733087778880241015794210562597472119217527986045531698434213200444226045051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9437781319641476314729617040750842384968405387021540391590653391658744958370004216969078286589536128733087778880241015794210562597472119217527986045531698434213200444226045051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G015082E2AtanSeries.hi) = q11EdgeS003G015082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G015082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f0f4acfc0943dbf6 : q11EdgeS003G015082E2AtanPositive.lo = N3.frac (13723591658819020615243351587114556071961027426910386166297128935013872195814697435639527661110351222753589047117612078616018652862259976189575785933083245709271719287919967109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb6536d7df9b000a : q11EdgeS003G015082E2AtanPositive.hi = N3.frac (13723591658832431103789404357906997791310420070874065852544299295085638226357544692912713777789998227513024120359295497168157301097117820593782661216894943219434281783449126011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E2AtanPositive_exact : atanP q11EdgeS003G015082E2AtanMagnitude = q11EdgeS003G015082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082E2AtanMagnitude q11EdgeS003G015082E2AtanReduced q11EdgeS003G015082E2AtanShifted q11EdgeS003G015082E2AtanPositive
    q11EdgeS003G015082E2AtanReduced_exact q11EdgeS003G015082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E2AtanMagnitude = N3.frac (1872555533058833031881) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (1 : Int) * 1394394888850000000000 < (1872555533058833031881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478160644208833031880 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082E2AtanShifted.lo = N3.frac (9437781319628065826257289209924741520886384808004660307249282352068983854548294389533837343339413406636011156292967773621502759705877246512626206422274704689094229711328607109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d07a39a6303435e
  have hBridge24 : q11EdgeS003G015082E2AtanShifted.hi = N3.frac (9437781319641476314729617040750842384968405387021540391590653391658744958370004216969078286589536128733087778880241015794210562597472119217527986045531698434213200444226045051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaf18d48dd8351fb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9437781319641476314729617040750842384968405387021540391590653391658744958370004216969078286589536128733087778880241015794210562597472119217527986045531698434213200444226045051 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13723591658819020615243351587114556071961027426910386166297128935013872195814697435639527661110351222753589047117612078616018652862259976189575785933083245709271719287919967109 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082E2AtanShifted.hi) = N3.frac (13723591658819020615243351587114556071961027426910386166297128935013872195814697435639527661110351222753589047117612078616018652862259976189575785933083245709271719287919967109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9437781319628065826257289209924741520886384808004660307249282352068983854548294389533837343339413406636011156292967773621502759705877246512626206422274704689094229711328607109 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13723591658832431103789404357906997791310420070874065852544299295085638226357544692912713777789998227513024120359295497168157301097117820593782661216894943219434281783449126011 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082E2AtanShifted.lo) = N3.frac (13723591658832431103789404357906997791310420070874065852544299295085638226357544692912713777789998227513024120359295497168157301097117820593782661216894943219434281783449126011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082E2AtanPositive.lo = N3.frac (13723591658819020615243351587114556071961027426910386166297128935013872195814697435639527661110351222753589047117612078616018652862259976189575785933083245709271719287919967109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0f4acfc0943dbf6
  have hBridge46 : q11EdgeS003G015082E2AtanPositive.hi = N3.frac (13723591658832431103789404357906997791310420070874065852544299295085638226357544692912713777789998227513024120359295497168157301097117820593782661216894943219434281783449126011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb6536d7df9b000a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13723591658819020615243351587114556071961027426910386166297128935013872195814697435639527661110351222753589047117612078616018652862259976189575785933083245709271719287919967109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13723591658819020615243351587114556071961027426910386166297128935013872195814697435639527661110351222753589047117612078616018652862259976189575785933083245709271719287919967109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082E2AtanShifted.hi) = q11EdgeS003G015082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13723591658832431103789404357906997791310420070874065852544299295085638226357544692912713777789998227513024120359295497168157301097117820593782661216894943219434281783449126011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13723591658832431103789404357906997791310420070874065852544299295085638226357544692912713777789998227513024120359295497168157301097117820593782661216894943219434281783449126011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082E2AtanShifted.lo) = q11EdgeS003G015082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082E2AtanValue_exact : atanI q11EdgeS003G015082E2AtanArgument = q11EdgeS003G015082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082E2AtanArgument q11EdgeS003G015082E2AtanMagnitude q11EdgeS003G015082E2AtanPositive q11EdgeS003G015082E2AtanValue
    q11EdgeS003G015082E2AtanMagnitude_exact q11EdgeS003G015082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E2AtanArgument = N3.frac (1872555533058833031881) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (0 : Int) * 1394394888850000000000 ≤ (1872555533058833031881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1872555533058833031881 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082E2AtanPositive.lo = N3.frac (13723591658819020615243351587114556071961027426910386166297128935013872195814697435639527661110351222753589047117612078616018652862259976189575785933083245709271719287919967109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0f4acfc0943dbf6
  have hBridge10 : q11EdgeS003G015082E2AtanPositive.hi = N3.frac (13723591658832431103789404357906997791310420070874065852544299295085638226357544692912713777789998227513024120359295497168157301097117820593782661216894943219434281783449126011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb6536d7df9b000a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1023347635861 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13723591658819020615243351587114556071961027426910386166297128935013872195814697435639527661110351222753589047117612078616018652862259976189575785933083245709271719287919967109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11423951903924159193974343978356930443616209500001417504661223313183759841663779886123898238754643988673795056173666121140897974184425574761776895946446417743018649228970819584 rfl
  have hInt13 : (13723591658819020615243351587114556071961027426910386166297128935013872195814697435639527661110351222753589047117612078616018652862259976189575785933083245709271719287919967109 : Int) * 1099511627776 < ((1023347635861 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3321036089344011859500069011002989937543654596399567839566262654405274844241076646347791892127391287212374012478928218720121157926515178246941456579897774256981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS003G015082E2AtanPositive.lo) = N3.frac (1023347635861) 1099511627776 := root129_rdn_cert (1023347635861 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1023347635863 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13723591658832431103789404357906997791310420070874065852544299295085638226357544692912713777789998227513024120359295497168157301097117820593782661216894943219434281783449126011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11423952001197873694092555268459871703922217851891675436921241766782845913936845621895150640001885386936742574251354028028696486905519167307480054688667617577612876039151681535 rfl
  have hInt17 : (13723591658832431103789404357906997791310420070874065852544299295085638226357544692912713777789998227513024120359295497168157301097117820593782661216894943219434281783449126011 : Int) * 1099511627776 ≤ (1023347635863 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3321035992070297359381857720900048677237646244509309907306244200806188771968010910576539490880149888949426494401240311832322645205421585701238297837676574422387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS003G015082E2AtanPositive.hi) = N3.frac (1023347635863) 1099511627776 := root129_rup_cert (1023347635863 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082E2AtanValue.lo = N3.frac (1023347635861) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G015082E2AtanValue.hi = N3.frac (1023347635863) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1023347635861 : Int) * 1099511627776 = (1023347635861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082E2AtanPositive.lo) = q11EdgeS003G015082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1023347635863 : Int) * 1099511627776 = (1023347635863 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082E2AtanPositive.hi) = q11EdgeS003G015082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082E2 : EV := ⟨⟨((-439526083491 : Rat) / 1099511627776), ((-439526083489 : Rat) / 1099511627776)⟩, ⟨((-53345442829 : Rat) / 68719476736), ((-853527085263 : Rat) / 1099511627776)⟩, ⟨((1023347635861 : Rat) / 1099511627776), ((1023347635863 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G015082E2AtU_exact : edge q11EdgeS003G015082E2U q11EdgeS003G015082Y = q11EdgeS003G015082E2 := by
  refine q11Edge082_exact q11EdgeS003G015082E2U q11EdgeS003G015082Y q11EdgeS003G015082E2LogArgument q11EdgeS003G015082E2AtanArgument q11EdgeS003G015082E2LogValue q11EdgeS003G015082E2AtanValue q11EdgeS003G015082E2
    q11EdgeS003G015082E2LogArgument_exact q11EdgeS003G015082E2AtanArgument_exact q11EdgeS003G015082E2LogValue_exact q11EdgeS003G015082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E2U = N3.frac (1872555533058833031881) (5074153319198756845000) := rfl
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
  have hInt18 : (0 : Int) * 5074153319198756845000 ≤ (1872555533058833031881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1872555533058833031881 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082E2LogValue.lo = N3.frac (-53345442829) (34359738368) := rfl
  have hBridge25 : q11EdgeS003G015082E2LogValue.hi = N3.frac (-853527085263) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-53345442829 : Int) * (68719476736 : Int) = (-53345442829 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.lo) = N3.frac (-53345442829) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-853527085263 : Int) * (1099511627776 : Int) = (-853527085263 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.hi) = N3.frac (-853527085263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082E2AtanValue.lo = N3.frac (1023347635861) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G015082E2AtanValue.hi = N3.frac (1023347635863) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-53345442829 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-122064919565 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.lo) - (1 : Rat)) = N3.frac (-122064919565) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (69738632194715230634019651584000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1872555533058833031881 : Int) * (-122064919565 : Int) * (69738632194715230634019651584000 : Int) = (-45714668104764430489863869130353 : Int) * 5074153319198756845000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS003G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.lo) - (1 : Rat))) = N3.frac (-45714668104764430489863869130353) (69738632194715230634019651584000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (1023347635861 : Int) * (8717329024339403829252456448 : Int) = (2229610489002045889140390625 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082E2AtanValue.lo) = N3.frac (2229610489002045889140390625) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (69738632194715230634019651584000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (69738632194715230634019651584000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-45714668104764430489863869130353 : Int) * 8717329024339403829252456448 + (2229610489002045889140390625 : Int) * 69738632194715230634019651584000) * (69738632194715230634019651584000 : Int) = (-27877784192748063376740744130353 : Int) * 69738632194715230634019651584000 * 8717329024339403829252456448 := rfl
  have hBridge57 : ((q11EdgeS003G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082E2AtanValue.lo)) = N3.frac (-27877784192748063376740744130353) (69738632194715230634019651584000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-853527085263 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1953038713039 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1953038713039) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5579090575577218450721572126720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1872555533058833031881 : Int) * (-1953038713039 : Int) * (5579090575577218450721572126720000 : Int) = (-3657173448379281883656050697396359 : Int) * 5074153319198756845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.hi) - (1 : Rat))) = N3.frac (-3657173448379281883656050697396359) (5579090575577218450721572126720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (1023347635863 : Int) * (8717329024339403829252456448 : Int) = (2229610489006403373168046875 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082E2AtanValue.hi) = N3.frac (2229610489006403373168046875) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5579090575577218450721572126720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5579090575577218450721572126720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3657173448379281883656050697396359 : Int) * 8717329024339403829252456448 + (2229610489006403373168046875 : Int) * 5579090575577218450721572126720000) * (5579090575577218450721572126720000 : Int) = (-2230222735415183724828500697396359 : Int) * 5579090575577218450721572126720000 * 8717329024339403829252456448 := rfl
  have hBridge77 : ((q11EdgeS003G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082E2AtanValue.hi)) = N3.frac (-2230222735415183724828500697396359) (5579090575577218450721572126720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (69738632194715230634019651584000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-439526083491 : Int) * 69738632194715230634019651584000 ≤ (-27877784192748063376740744130353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6081730585615530737969840259072 rfl
  have hInt80 : (-27877784192748063376740744130353 : Int) * 1099511627776 < ((-439526083491 : Int)+1) * 69738632194715230634019651584000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63656901609099699896049811324927 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082E2AtanValue.lo))) = N3.frac (-439526083491) 1099511627776 := root129_rdn_cert (-439526083491 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5579090575577218450721572126720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-439526083489 : Int)-1) * 5579090575577218450721572126720000 < (-2230222735415183724828500697396359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32651241530493080969690707132415 rfl
  have hInt84 : (-2230222735415183724828500697396359 : Int) * 1099511627776 ≤ (-439526083489 : Int) * 5579090575577218450721572126720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546439334046725369751881419587584 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082E2AtanValue.hi))) = N3.frac (-439526083489) 1099511627776 := root129_rup_cert (-439526083489 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082E2.g.lo = N3.frac (-439526083491) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-439526083491 : Int) * 1099511627776 = (-439526083491 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082E2AtanValue.lo))) = q11EdgeS003G015082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082E2.g.hi = N3.frac (-439526083489) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-439526083489 : Int) * 1099511627776 = (-439526083489 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082E2AtanValue.hi))) = q11EdgeS003G015082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082E2.l.lo = N3.frac (-53345442829) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-53345442829 : Int) * 68719476736 = (-53345442829 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.lo) = q11EdgeS003G015082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082E2.l.hi = N3.frac (-853527085263) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-853527085263 : Int) * 1099511627776 = (-853527085263 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E2LogValue.hi) = q11EdgeS003G015082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082E2.a.lo = N3.frac (1023347635861) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1023347635861 : Int) * 1099511627776 = (1023347635861 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G015082E2AtanValue.lo = q11EdgeS003G015082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082E2.a.hi = N3.frac (1023347635863) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1023347635863 : Int) * 1099511627776 = (1023347635863 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G015082E2AtanValue.hi = q11EdgeS003G015082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082E2_exact : edge (q11EdgeS003G015082X - 2) q11EdgeS003G015082Y = q11EdgeS003G015082E2 := by
  rw [q11EdgeS003G015082E2U_exact]
  exact q11EdgeS003G015082E2AtU_exact

end Li2Lean.P0.Q11Data
end
