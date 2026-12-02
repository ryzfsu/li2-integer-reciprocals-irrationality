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
def q11EdgeS003G015082F03U : Rat := ((29780398788651995679381 : Rat) / 5074153319198756845000)
def q11EdgeS003G015082F03LogArgument : Rat := ((888816489117196255478785936346387491748543161 : Rat) / 25747031906735761170500941393434354025000000)
def q11EdgeS003G015082F03AtanArgument : Rat := ((29780398788651995679381 : Rat) / 1394394888850000000000)
theorem q11EdgeS003G015082F03U_exact : q11EdgeS003G015082X + frequencyEdge 3 = q11EdgeS003G015082F03U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 2 + (7 : Int) * 5074153319198756845000) * (5074153319198756845000 : Int) = (29780398788651995679381 : Int) * 5074153319198756845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G015082X + frequencyEdge 3) = N3.frac (29780398788651995679381) (5074153319198756845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082F03U = N3.frac (29780398788651995679381) (5074153319198756845000) := rfl
  have hInt9 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29780398788651995679381 : Int) * 5074153319198756845000 = (29780398788651995679381 : Int) * 5074153319198756845000 := rfl
  have hBridge12 : (q11EdgeS003G015082X + frequencyEdge 3) = q11EdgeS003G015082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082F03LogArgument_exact : q11EdgeS003G015082F03U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082F03LogArgument := by
  have hBridge1 : q11EdgeS003G015082F03U = N3.frac (29780398788651995679381) (5074153319198756845000) := rfl
  have hInt2 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29780398788651995679381 : Int) * (29780398788651995679381 : Int) * (25747031906735761170500941393434354025000000 : Int) = (886872152011145251624463436346387491748543161 : Int) * 5074153319198756845000 * 5074153319198756845000 := rfl
  have hBridge6 : (q11EdgeS003G015082F03U * q11EdgeS003G015082F03U) = N3.frac (886872152011145251624463436346387491748543161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03U ^ 2) = (q11EdgeS003G015082F03U * q11EdgeS003G015082F03U) := pow_two q11EdgeS003G015082F03U
  have hBridge8 : (q11EdgeS003G015082F03U ^ 2) = N3.frac (886872152011145251624463436346387491748543161) (25747031906735761170500941393434354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((886872152011145251624463436346387491748543161 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 25747031906735761170500941393434354025000000) * (25747031906735761170500941393434354025000000 : Int) = (888816489117196255478785936346387491748543161 : Int) * 25747031906735761170500941393434354025000000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082F03U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (888816489117196255478785936346387491748543161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082F03LogArgument = N3.frac (888816489117196255478785936346387491748543161) (25747031906735761170500941393434354025000000) := rfl
  have hInt23 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (888816489117196255478785936346387491748543161 : Int) * 25747031906735761170500941393434354025000000 = (888816489117196255478785936346387491748543161 : Int) * 25747031906735761170500941393434354025000000 := rfl
  have hBridge26 : ((q11EdgeS003G015082F03U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082F03AtanArgument_exact : q11EdgeS003G015082F03U / q11EdgeS003G015082Y = q11EdgeS003G015082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G015082F03U = N3.frac (29780398788651995679381) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29780398788651995679381 : Int) * 1014830663839751369 * (1394394888850000000000 : Int) = (29780398788651995679381 : Int) * 5074153319198756845000 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082F03U / q11EdgeS003G015082Y) = N3.frac (29780398788651995679381) (1394394888850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082F03AtanArgument = N3.frac (29780398788651995679381) (1394394888850000000000) := rfl
  have hInt10 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29780398788651995679381 : Int) * 1394394888850000000000 = (29780398788651995679381 : Int) * 1394394888850000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082F03U / q11EdgeS003G015082Y) = q11EdgeS003G015082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082F03LogK : Int := 5
def q11EdgeS003G015082F03LogDown : Rat := ((1186136799529 : Rat) / 1099511627776)
def q11EdgeS003G015082F03LogUp : Rat := ((593068399765 : Rat) / 549755813888)
def q11EdgeS003G015082F03LogY : Rat := ((86625171753 : Rat) / 2285648427305)
theorem q11EdgeS003G015082F03LogK_exact : logRed q11EdgeS003G015082F03LogArgument = q11EdgeS003G015082F03LogK := by
  have hBridge1 : q11EdgeS003G015082F03LogArgument = N3.frac (888816489117196255478785936346387491748543161) (25747031906735761170500941393434354025000000) := rfl
  have hInt2 : (25747031906735761170500941393434354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5107384956312907509630030793642056373506441 : Int) * 888816489117196255478785936346387491748543161 + (-176312670986065123380858813928087016646575960 : Int) * 25747031906735761170500941393434354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082F03LogArgument.num = (888816489117196255478785936346387491748543161 : Int) ∧ q11EdgeS003G015082F03LogArgument.den = (25747031906735761170500941393434354025000000 : Nat) := N3.canonical hInt2 (5107384956312907509630030793642056373506441) (-176312670986065123380858813928087016646575960) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 888816489117196255478785936346387491748543161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (888816489117196255478785936346387491748543161 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 888816489117196255478785936346387491748543161 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25747031906735761170500941393434354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25747031906735761170500941393434354025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25747031906735761170500941393434354025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (823905021015544357456030124589899328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (888816489117196255478785936346387491748543161 : Int) * 1 * (823905021015544357456030124589899328800000000 : Int) = (888816489117196255478785936346387491748543161 : Int) * 25747031906735761170500941393434354025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082F03LogArgument / pow2z (5 : Int)) = N3.frac (888816489117196255478785936346387491748543161) (823905021015544357456030124589899328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (823905021015544357456030124589899328800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823905021015544357456030124589899328799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (888816489117196255478785936346387491748543161 : Int) * 3 ≤ (4 : Int) * 823905021015544357456030124589899328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 629170616710588663387762689320434839954370517 rfl
  have hBridge42 : (q11EdgeS003G015082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (823905021015544357456030124589899328800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823905021015544357456030124589899328799999999 rfl
  have hInt45 : (2 : Int) * 823905021015544357456030124589899328800000000 ≤ (888816489117196255478785936346387491748543161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1018639425320500051524297559859363817645629483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G015082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G015082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 888816489117196255478785936346387491748543161 : Int) - (Nat.log2 25747031906735761170500941393434354025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G015082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G015082F03LogDown_exact : rdn (q11EdgeS003G015082F03LogArgument / pow2z q11EdgeS003G015082F03LogK) = q11EdgeS003G015082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G015082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G015082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F03LogArgument = N3.frac (888816489117196255478785936346387491748543161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (823905021015544357456030124589899328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (888816489117196255478785936346387491748543161 : Int) * 1 * (823905021015544357456030124589899328800000000 : Int) = (888816489117196255478785936346387491748543161 : Int) * 25747031906735761170500941393434354025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F03LogArgument / pow2z q11EdgeS003G015082F03LogK) = N3.frac (888816489117196255478785936346387491748543161) (823905021015544357456030124589899328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (823905021015544357456030124589899328800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1186136799529 : Int) * 823905021015544357456030124589899328800000000 ≤ (888816489117196255478785936346387491748543161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146574582101562785598519726549203292502439936 rfl
  have hInt18 : (888816489117196255478785936346387491748543161 : Int) * 1099511627776 < ((1186136799529 : Int)+1) * 823905021015544357456030124589899328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 677330438913981571857510398040696036297560063 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082F03LogArgument / pow2z q11EdgeS003G015082F03LogK)) = N3.frac (1186136799529) 1099511627776 := root129_rdn_cert (1186136799529 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082F03LogDown = N3.frac (1186136799529) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1186136799529 : Int) * 1099511627776 = (1186136799529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082F03LogArgument / pow2z q11EdgeS003G015082F03LogK)) = q11EdgeS003G015082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082F03LogUp_exact : rup (q11EdgeS003G015082F03LogArgument / pow2z q11EdgeS003G015082F03LogK) = q11EdgeS003G015082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G015082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G015082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F03LogArgument = N3.frac (888816489117196255478785936346387491748543161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (823905021015544357456030124589899328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (888816489117196255478785936346387491748543161 : Int) * 1 * (823905021015544357456030124589899328800000000 : Int) = (888816489117196255478785936346387491748543161 : Int) * 25747031906735761170500941393434354025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F03LogArgument / pow2z q11EdgeS003G015082F03LogK) = N3.frac (888816489117196255478785936346387491748543161) (823905021015544357456030124589899328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (823905021015544357456030124589899328800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1186136799530 : Int)-1) * 823905021015544357456030124589899328800000000 < (888816489117196255478785936346387491748543161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146574582101562785598519726549203292502439935 rfl
  have hInt18 : (888816489117196255478785936346387491748543161 : Int) * 1099511627776 ≤ (1186136799530 : Int) * 823905021015544357456030124589899328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 677330438913981571857510398040696036297560064 rfl
  have hBridge19 : (rup (q11EdgeS003G015082F03LogArgument / pow2z q11EdgeS003G015082F03LogK)) = N3.frac (1186136799530) 1099511627776 := root129_rup_cert (1186136799530 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082F03LogUp = N3.frac (593068399765) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1186136799530 : Int) * 549755813888 = (593068399765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082F03LogArgument / pow2z q11EdgeS003G015082F03LogK)) = q11EdgeS003G015082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082F03LogY_exact : logCoordinate q11EdgeS003G015082F03LogDown = q11EdgeS003G015082F03LogY := by
  have hBridge1 : q11EdgeS003G015082F03LogDown = N3.frac (1186136799529) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1186136799529 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (86625171753 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082F03LogDown - (1 : Rat)) = N3.frac (86625171753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1186136799529 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2285648427305 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082F03LogDown + (1 : Rat)) = N3.frac (2285648427305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86625171753 : Int) * 1099511627776 * (2285648427305 : Int) = (86625171753 : Int) * 1099511627776 * (2285648427305 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082F03LogDown - (1 : Rat)) / (q11EdgeS003G015082F03LogDown + (1 : Rat))) = N3.frac (86625171753) (2285648427305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082F03LogDown = ((q11EdgeS003G015082F03LogDown - (1 : Rat)) / (q11EdgeS003G015082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082F03LogDown = N3.frac (86625171753) (2285648427305) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt23 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86625171753 : Int) * 2285648427305 = (86625171753 : Int) * 2285648427305 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082F03LogDown = q11EdgeS003G015082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082F03LogH0 : Rat := ((299773392725208660933153681906216808432306805474359038453259982983765672068914575300406627472594073557367331830932915683640668 : Rat) / 299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125)
def q11EdgeS003G015082F03LogH1 : Rat := ((57403803368314971064866242999018615751539073450076505731960748419805891614744771838181098246343067181 : Rat) / 172062969104826506771328261042131800555895978197603489432072711923949457226150993537022345412152734375)
def q11EdgeS003G015082F03LogH2 : Rat := ((2197977006638011213453795270360379032976884162746513071547229437535053576928 : Rat) / 10978608538775263125423141253130074542818056753882294872831320516133134328125)
def q11EdgeS003G015082F03LogH3 : Rat := ((300549415289356275446451776373227297261910208953367 : Rat) / 2101495389880869333507452182510479888709942430598125)
def q11EdgeS003G015082F03LogH4 : Rat := ((57533611349091149307030356 : Rat) / 517194684590940167086739475)
def q11EdgeS003G015082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082F03LogP1 : Rat := ((7503920381236749093009 : Rat) / 5224188733241819869563025)
def q11EdgeS003G015082F03LogP2 : Rat := ((56308821087940277849483049565898584132674081 : Rat) / 27292147920530770565031846526110128424804447150625)
def q11EdgeS003G015082F03LogP3 : Rat := ((422536910205208706586514619360404153056462125415832728598552599729 : Rat) / 142579331672406014615884951339351617439195542258211621725082084625105640625)
def q11EdgeS003G015082F03LogP4 : Rat := ((3170683332313667735967104429324901249041524141586239535576079225671143160405019769194561 : Rat) / 744861338116132063945143987195375759982233671851097356848799618718395918727926378948148681437890625)
def q11EdgeS003G015082F03LogP5 : Rat := ((23792555279796183611929696250750899014597706634241584591256834986187043709925950233297064473695267835205924049 : Rat) / 3891296210413722845628040065351527912472935565733077691453997816116726924397144535640253398517310863856442978940396494140625)
def q11EdgeS003G015082F03LogP6 : Rat := ((178537440485764605614435683127652942889350690505441697988735875712973816447402951597981554139918510657665033401869476066344490873441 : Rat) / 20328865820149960900748045161482301981165905326476318108578714061974704849923825414449939317990388530552440917067626468338263889817186941191650390625)
theorem q11EdgeS003G015082F03LogH6_exact : hsum (q11EdgeS003G015082F03LogY ^ 2) 6 0 = q11EdgeS003G015082F03LogH6 := by
  have hBridge1 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt2 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge6 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge8 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082F03LogH5_exact : hsum (q11EdgeS003G015082F03LogY ^ 2) 5 1 = q11EdgeS003G015082F03LogH5 := by
  have hBridge1 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt2 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge6 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge8 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7503920381236749093009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5224188733241819869563025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH6)) = q11EdgeS003G015082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F03LogY ^ 2) 5 0 q11EdgeS003G015082F03LogH6 q11EdgeS003G015082F03LogH5 q11EdgeS003G015082F03LogH6_exact hBridge32
theorem q11EdgeS003G015082F03LogH4_exact : hsum (q11EdgeS003G015082F03LogY ^ 2) 4 2 = q11EdgeS003G015082F03LogH4 := by
  have hBridge1 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt2 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge6 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge8 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F03LogH4 = N3.frac (57533611349091149307030356) (517194684590940167086739475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57466076065660018565193275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7503920381236749093009 : Int) * (1 : Int) * (57466076065660018565193275 : Int) = (7503920381236749093009 : Int) * 5224188733241819869563025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH5) = N3.frac (7503920381236749093009) (57466076065660018565193275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57466076065660018565193275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (517194684590940167086739475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57466076065660018565193275 + (7503920381236749093009 : Int) * 9) * (517194684590940167086739475 : Int) = (57533611349091149307030356 : Int) * 9 * 57466076065660018565193275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH5)) = N3.frac (57533611349091149307030356) (517194684590940167086739475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (517194684590940167086739475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (517194684590940167086739475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57533611349091149307030356 : Int) * 517194684590940167086739475 = (57533611349091149307030356 : Int) * 517194684590940167086739475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH5)) = q11EdgeS003G015082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F03LogY ^ 2) 4 1 q11EdgeS003G015082F03LogH5 q11EdgeS003G015082F03LogH4 q11EdgeS003G015082F03LogH5_exact hBridge32
theorem q11EdgeS003G015082F03LogH3_exact : hsum (q11EdgeS003G015082F03LogY ^ 2) 3 3 = q11EdgeS003G015082F03LogH3 := by
  have hBridge1 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt2 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge6 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge8 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F03LogH3 = N3.frac (300549415289356275446451776373227297261910208953367) (2101495389880869333507452182510479888709942430598125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F03LogH4 = N3.frac (57533611349091149307030356) (517194684590940167086739475) := rfl
  have hInt19 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (517194684590940167086739475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (300213627125838476215350311787211412672848918656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7503920381236749093009 : Int) * (57533611349091149307030356 : Int) * (300213627125838476215350311787211412672848918656875 : Int) = (47969737645399890157352083716554941294470042356 : Int) * 5224188733241819869563025 * 517194684590940167086739475 := rfl
  have hBridge23 : ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH4) = N3.frac (47969737645399890157352083716554941294470042356) (300213627125838476215350311787211412672848918656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (300213627125838476215350311787211412672848918656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2101495389880869333507452182510479888709942430598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 300213627125838476215350311787211412672848918656875 + (47969737645399890157352083716554941294470042356 : Int) * 7) * (2101495389880869333507452182510479888709942430598125 : Int) = (300549415289356275446451776373227297261910208953367 : Int) * 7 * 300213627125838476215350311787211412672848918656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH4)) = N3.frac (300549415289356275446451776373227297261910208953367) (2101495389880869333507452182510479888709942430598125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2101495389880869333507452182510479888709942430598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2101495389880869333507452182510479888709942430598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (300549415289356275446451776373227297261910208953367 : Int) * 2101495389880869333507452182510479888709942430598125 = (300549415289356275446451776373227297261910208953367 : Int) * 2101495389880869333507452182510479888709942430598125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH4)) = q11EdgeS003G015082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F03LogY ^ 2) 3 2 q11EdgeS003G015082F03LogH4 q11EdgeS003G015082F03LogH3 q11EdgeS003G015082F03LogH4_exact hBridge32
theorem q11EdgeS003G015082F03LogH2_exact : hsum (q11EdgeS003G015082F03LogY ^ 2) 2 4 = q11EdgeS003G015082F03LogH2 := by
  have hBridge1 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt2 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge6 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge8 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F03LogH2 = N3.frac (2197977006638011213453795270360379032976884162746513071547229437535053576928) (10978608538775263125423141253130074542818056753882294872831320516133134328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F03LogH3 = N3.frac (300549415289356275446451776373227297261910208953367) (2101495389880869333507452182510479888709942430598125) := rfl
  have hInt19 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2101495389880869333507452182510479888709942430598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10978608538775263125423141253130074542818056753882294872831320516133134328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7503920381236749093009 : Int) * (300549415289356275446451776373227297261910208953367 : Int) * (10978608538775263125423141253130074542818056753882294872831320516133134328125 : Int) = (2255298882958588369167019734364124413272811970054096980965334308426711303 : Int) * 5224188733241819869563025 * 2101495389880869333507452182510479888709942430598125 := rfl
  have hBridge23 : ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH3) = N3.frac (2255298882958588369167019734364124413272811970054096980965334308426711303) (10978608538775263125423141253130074542818056753882294872831320516133134328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10978608538775263125423141253130074542818056753882294872831320516133134328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10978608538775263125423141253130074542818056753882294872831320516133134328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10978608538775263125423141253130074542818056753882294872831320516133134328125 + (2255298882958588369167019734364124413272811970054096980965334308426711303 : Int) * 5) * (10978608538775263125423141253130074542818056753882294872831320516133134328125 : Int) = (2197977006638011213453795270360379032976884162746513071547229437535053576928 : Int) * 5 * 10978608538775263125423141253130074542818056753882294872831320516133134328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH3)) = N3.frac (2197977006638011213453795270360379032976884162746513071547229437535053576928) (10978608538775263125423141253130074542818056753882294872831320516133134328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10978608538775263125423141253130074542818056753882294872831320516133134328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10978608538775263125423141253130074542818056753882294872831320516133134328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2197977006638011213453795270360379032976884162746513071547229437535053576928 : Int) * 10978608538775263125423141253130074542818056753882294872831320516133134328125 = (2197977006638011213453795270360379032976884162746513071547229437535053576928 : Int) * 10978608538775263125423141253130074542818056753882294872831320516133134328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH3)) = q11EdgeS003G015082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F03LogY ^ 2) 2 3 q11EdgeS003G015082F03LogH3 q11EdgeS003G015082F03LogH2 q11EdgeS003G015082F03LogH3_exact hBridge32
theorem q11EdgeS003G015082F03LogH1_exact : hsum (q11EdgeS003G015082F03LogY ^ 2) 1 5 = q11EdgeS003G015082F03LogH1 := by
  have hBridge1 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt2 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge6 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge8 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F03LogH1 = N3.frac (57403803368314971064866242999018615751539073450076505731960748419805891614744771838181098246343067181) (172062969104826506771328261042131800555895978197603489432072711923949457226150993537022345412152734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F03LogH2 = N3.frac (2197977006638011213453795270360379032976884162746513071547229437535053576928) (10978608538775263125423141253130074542818056753882294872831320516133134328125) := rfl
  have hInt19 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10978608538775263125423141253130074542818056753882294872831320516133134328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57354323034942168923776087014043933518631992732534496477357570641316485742050331179007448470717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7503920381236749093009 : Int) * (2197977006638011213453795270360379032976884162746513071547229437535053576928 : Int) * (57354323034942168923776087014043933518631992732534496477357570641316485742050331179007448470717578125 : Int) = (16493444457600713696718661658227410969026905847336418201059259496468624231480219724549925208496352 : Int) * 5224188733241819869563025 * 10978608538775263125423141253130074542818056753882294872831320516133134328125 := rfl
  have hBridge23 : ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH2) = N3.frac (16493444457600713696718661658227410969026905847336418201059259496468624231480219724549925208496352) (57354323034942168923776087014043933518631992732534496477357570641316485742050331179007448470717578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57354323034942168923776087014043933518631992732534496477357570641316485742050331179007448470717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172062969104826506771328261042131800555895978197603489432072711923949457226150993537022345412152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57354323034942168923776087014043933518631992732534496477357570641316485742050331179007448470717578125 + (16493444457600713696718661658227410969026905847336418201059259496468624231480219724549925208496352 : Int) * 3) * (172062969104826506771328261042131800555895978197603489432072711923949457226150993537022345412152734375 : Int) = (57403803368314971064866242999018615751539073450076505731960748419805891614744771838181098246343067181 : Int) * 3 * 57354323034942168923776087014043933518631992732534496477357570641316485742050331179007448470717578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH2)) = N3.frac (57403803368314971064866242999018615751539073450076505731960748419805891614744771838181098246343067181) (172062969104826506771328261042131800555895978197603489432072711923949457226150993537022345412152734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172062969104826506771328261042131800555895978197603489432072711923949457226150993537022345412152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172062969104826506771328261042131800555895978197603489432072711923949457226150993537022345412152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57403803368314971064866242999018615751539073450076505731960748419805891614744771838181098246343067181 : Int) * 172062969104826506771328261042131800555895978197603489432072711923949457226150993537022345412152734375 = (57403803368314971064866242999018615751539073450076505731960748419805891614744771838181098246343067181 : Int) * 172062969104826506771328261042131800555895978197603489432072711923949457226150993537022345412152734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH2)) = q11EdgeS003G015082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F03LogY ^ 2) 1 4 q11EdgeS003G015082F03LogH2 q11EdgeS003G015082F03LogH1 q11EdgeS003G015082F03LogH2_exact hBridge32
theorem q11EdgeS003G015082F03LogH0_exact : hsum (q11EdgeS003G015082F03LogY ^ 2) 0 6 = q11EdgeS003G015082F03LogH0 := by
  have hBridge1 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt2 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge6 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge8 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F03LogH0 = N3.frac (299773392725208660933153681906216808432306805474359038453259982983765672068914575300406627472594073557367331830932915683640668) (299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F03LogH1 = N3.frac (57403803368314971064866242999018615751539073450076505731960748419805891614744771838181098246343067181) (172062969104826506771328261042131800555895978197603489432072711923949457226150993537022345412152734375) := rfl
  have hInt19 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172062969104826506771328261042131800555895978197603489432072711923949457226150993537022345412152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7503920381236749093009 : Int) * (57403803368314971064866242999018615751539073450076505731960748419805891614744771838181098246343067181 : Int) * (299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 : Int) = (143584523352001819794596874149159171890766912912056211302151142777698890334446056107115786761137040421222452522385634812543 : Int) * 5224188733241819869563025 * 172062969104826506771328261042131800555895978197603489432072711923949457226150993537022345412152734375 := rfl
  have hBridge23 : ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH1) = N3.frac (143584523352001819794596874149159171890766912912056211302151142777698890334446056107115786761137040421222452522385634812543) (299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 + (143584523352001819794596874149159171890766912912056211302151142777698890334446056107115786761137040421222452522385634812543 : Int) * 1) * (299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 : Int) = (299773392725208660933153681906216808432306805474359038453259982983765672068914575300406627472594073557367331830932915683640668 : Int) * 1 * 299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH1)) = N3.frac (299773392725208660933153681906216808432306805474359038453259982983765672068914575300406627472594073557367331830932915683640668) (299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299773392725208660933153681906216808432306805474359038453259982983765672068914575300406627472594073557367331830932915683640668 : Int) * 299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 = (299773392725208660933153681906216808432306805474359038453259982983765672068914575300406627472594073557367331830932915683640668 : Int) * 299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082F03LogY ^ 2) * q11EdgeS003G015082F03LogH1)) = q11EdgeS003G015082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F03LogY ^ 2) 0 5 q11EdgeS003G015082F03LogH1 q11EdgeS003G015082F03LogH0 q11EdgeS003G015082F03LogH1_exact hBridge32
theorem q11EdgeS003G015082F03LogP0_exact : (q11EdgeS003G015082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082F03LogP0 := by
  have hBridge1 : q11EdgeS003G015082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082F03LogP1_exact : (q11EdgeS003G015082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082F03LogP1 := by
  have hBridge1 : q11EdgeS003G015082F03LogP1 = N3.frac (7503920381236749093009) (5224188733241819869563025) := rfl
  have hBridge2 : q11EdgeS003G015082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt4 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge8 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge10 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7503920381236749093009 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 1 * 5224188733241819869563025 := rfl
  have hBridge15 : (q11EdgeS003G015082F03LogP0 * (q11EdgeS003G015082F03LogY ^ 2)) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7503920381236749093009 : Int) * 5224188733241819869563025 = (7503920381236749093009 : Int) * 5224188733241819869563025 := rfl
  have hBridge19 : (q11EdgeS003G015082F03LogP0 * (q11EdgeS003G015082F03LogY ^ 2)) = q11EdgeS003G015082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F03LogY ^ 2) 0 q11EdgeS003G015082F03LogP0 q11EdgeS003G015082F03LogP1 q11EdgeS003G015082F03LogP0_exact hBridge19
theorem q11EdgeS003G015082F03LogP2_exact : (q11EdgeS003G015082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082F03LogP2 := by
  have hBridge1 : q11EdgeS003G015082F03LogP2 = N3.frac (56308821087940277849483049565898584132674081) (27292147920530770565031846526110128424804447150625) := rfl
  have hBridge2 : q11EdgeS003G015082F03LogP1 = N3.frac (7503920381236749093009) (5224188733241819869563025) := rfl
  have hBridge3 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt4 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge8 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge10 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge9.trans hBridge8
  have hInt11 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27292147920530770565031846526110128424804447150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7503920381236749093009 : Int) * (7503920381236749093009 : Int) * (27292147920530770565031846526110128424804447150625 : Int) = (56308821087940277849483049565898584132674081 : Int) * 5224188733241819869563025 * 5224188733241819869563025 := rfl
  have hBridge15 : (q11EdgeS003G015082F03LogP1 * (q11EdgeS003G015082F03LogY ^ 2)) = N3.frac (56308821087940277849483049565898584132674081) (27292147920530770565031846526110128424804447150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27292147920530770565031846526110128424804447150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27292147920530770565031846526110128424804447150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56308821087940277849483049565898584132674081 : Int) * 27292147920530770565031846526110128424804447150625 = (56308821087940277849483049565898584132674081 : Int) * 27292147920530770565031846526110128424804447150625 := rfl
  have hBridge19 : (q11EdgeS003G015082F03LogP1 * (q11EdgeS003G015082F03LogY ^ 2)) = q11EdgeS003G015082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F03LogY ^ 2) 1 q11EdgeS003G015082F03LogP1 q11EdgeS003G015082F03LogP2 q11EdgeS003G015082F03LogP1_exact hBridge19
theorem q11EdgeS003G015082F03LogP3_exact : (q11EdgeS003G015082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082F03LogP3 := by
  have hBridge1 : q11EdgeS003G015082F03LogP3 = N3.frac (422536910205208706586514619360404153056462125415832728598552599729) (142579331672406014615884951339351617439195542258211621725082084625105640625) := rfl
  have hBridge2 : q11EdgeS003G015082F03LogP2 = N3.frac (56308821087940277849483049565898584132674081) (27292147920530770565031846526110128424804447150625) := rfl
  have hBridge3 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt4 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge8 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge10 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge9.trans hBridge8
  have hInt11 : (27292147920530770565031846526110128424804447150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142579331672406014615884951339351617439195542258211621725082084625105640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56308821087940277849483049565898584132674081 : Int) * (7503920381236749093009 : Int) * (142579331672406014615884951339351617439195542258211621725082084625105640625 : Int) = (422536910205208706586514619360404153056462125415832728598552599729 : Int) * 27292147920530770565031846526110128424804447150625 * 5224188733241819869563025 := rfl
  have hBridge15 : (q11EdgeS003G015082F03LogP2 * (q11EdgeS003G015082F03LogY ^ 2)) = N3.frac (422536910205208706586514619360404153056462125415832728598552599729) (142579331672406014615884951339351617439195542258211621725082084625105640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142579331672406014615884951339351617439195542258211621725082084625105640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142579331672406014615884951339351617439195542258211621725082084625105640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (422536910205208706586514619360404153056462125415832728598552599729 : Int) * 142579331672406014615884951339351617439195542258211621725082084625105640625 = (422536910205208706586514619360404153056462125415832728598552599729 : Int) * 142579331672406014615884951339351617439195542258211621725082084625105640625 := rfl
  have hBridge19 : (q11EdgeS003G015082F03LogP2 * (q11EdgeS003G015082F03LogY ^ 2)) = q11EdgeS003G015082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F03LogY ^ 2) 2 q11EdgeS003G015082F03LogP2 q11EdgeS003G015082F03LogP3 q11EdgeS003G015082F03LogP2_exact hBridge19
theorem q11EdgeS003G015082F03LogP4_exact : (q11EdgeS003G015082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082F03LogP4 := by
  have hBridge1 : q11EdgeS003G015082F03LogP4 = N3.frac (3170683332313667735967104429324901249041524141586239535576079225671143160405019769194561) (744861338116132063945143987195375759982233671851097356848799618718395918727926378948148681437890625) := rfl
  have hBridge2 : q11EdgeS003G015082F03LogP3 = N3.frac (422536910205208706586514619360404153056462125415832728598552599729) (142579331672406014615884951339351617439195542258211621725082084625105640625) := rfl
  have hBridge3 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt4 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge8 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge10 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge9.trans hBridge8
  have hInt11 : (142579331672406014615884951339351617439195542258211621725082084625105640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (744861338116132063945143987195375759982233671851097356848799618718395918727926378948148681437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (422536910205208706586514619360404153056462125415832728598552599729 : Int) * (7503920381236749093009 : Int) * (744861338116132063945143987195375759982233671851097356848799618718395918727926378948148681437890625 : Int) = (3170683332313667735967104429324901249041524141586239535576079225671143160405019769194561 : Int) * 142579331672406014615884951339351617439195542258211621725082084625105640625 * 5224188733241819869563025 := rfl
  have hBridge15 : (q11EdgeS003G015082F03LogP3 * (q11EdgeS003G015082F03LogY ^ 2)) = N3.frac (3170683332313667735967104429324901249041524141586239535576079225671143160405019769194561) (744861338116132063945143987195375759982233671851097356848799618718395918727926378948148681437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (744861338116132063945143987195375759982233671851097356848799618718395918727926378948148681437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (744861338116132063945143987195375759982233671851097356848799618718395918727926378948148681437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3170683332313667735967104429324901249041524141586239535576079225671143160405019769194561 : Int) * 744861338116132063945143987195375759982233671851097356848799618718395918727926378948148681437890625 = (3170683332313667735967104429324901249041524141586239535576079225671143160405019769194561 : Int) * 744861338116132063945143987195375759982233671851097356848799618718395918727926378948148681437890625 := rfl
  have hBridge19 : (q11EdgeS003G015082F03LogP3 * (q11EdgeS003G015082F03LogY ^ 2)) = q11EdgeS003G015082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F03LogY ^ 2) 3 q11EdgeS003G015082F03LogP3 q11EdgeS003G015082F03LogP4 q11EdgeS003G015082F03LogP3_exact hBridge19
theorem q11EdgeS003G015082F03LogP5_exact : (q11EdgeS003G015082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082F03LogP5 := by
  have hBridge1 : q11EdgeS003G015082F03LogP5 = N3.frac (23792555279796183611929696250750899014597706634241584591256834986187043709925950233297064473695267835205924049) (3891296210413722845628040065351527912472935565733077691453997816116726924397144535640253398517310863856442978940396494140625) := rfl
  have hBridge2 : q11EdgeS003G015082F03LogP4 = N3.frac (3170683332313667735967104429324901249041524141586239535576079225671143160405019769194561) (744861338116132063945143987195375759982233671851097356848799618718395918727926378948148681437890625) := rfl
  have hBridge3 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt4 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge8 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge10 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge9.trans hBridge8
  have hInt11 : (744861338116132063945143987195375759982233671851097356848799618718395918727926378948148681437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3891296210413722845628040065351527912472935565733077691453997816116726924397144535640253398517310863856442978940396494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3170683332313667735967104429324901249041524141586239535576079225671143160405019769194561 : Int) * (7503920381236749093009 : Int) * (3891296210413722845628040065351527912472935565733077691453997816116726924397144535640253398517310863856442978940396494140625 : Int) = (23792555279796183611929696250750899014597706634241584591256834986187043709925950233297064473695267835205924049 : Int) * 744861338116132063945143987195375759982233671851097356848799618718395918727926378948148681437890625 * 5224188733241819869563025 := rfl
  have hBridge15 : (q11EdgeS003G015082F03LogP4 * (q11EdgeS003G015082F03LogY ^ 2)) = N3.frac (23792555279796183611929696250750899014597706634241584591256834986187043709925950233297064473695267835205924049) (3891296210413722845628040065351527912472935565733077691453997816116726924397144535640253398517310863856442978940396494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3891296210413722845628040065351527912472935565733077691453997816116726924397144535640253398517310863856442978940396494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3891296210413722845628040065351527912472935565733077691453997816116726924397144535640253398517310863856442978940396494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23792555279796183611929696250750899014597706634241584591256834986187043709925950233297064473695267835205924049 : Int) * 3891296210413722845628040065351527912472935565733077691453997816116726924397144535640253398517310863856442978940396494140625 = (23792555279796183611929696250750899014597706634241584591256834986187043709925950233297064473695267835205924049 : Int) * 3891296210413722845628040065351527912472935565733077691453997816116726924397144535640253398517310863856442978940396494140625 := rfl
  have hBridge19 : (q11EdgeS003G015082F03LogP4 * (q11EdgeS003G015082F03LogY ^ 2)) = q11EdgeS003G015082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F03LogY ^ 2) 4 q11EdgeS003G015082F03LogP4 q11EdgeS003G015082F03LogP5 q11EdgeS003G015082F03LogP4_exact hBridge19
theorem q11EdgeS003G015082F03LogP6_exact : (q11EdgeS003G015082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082F03LogP6 := by
  have hBridge1 : q11EdgeS003G015082F03LogP6 = N3.frac (178537440485764605614435683127652942889350690505441697988735875712973816447402951597981554139918510657665033401869476066344490873441) (20328865820149960900748045161482301981165905326476318108578714061974704849923825414449939317990388530552440917067626468338263889817186941191650390625) := rfl
  have hBridge2 : q11EdgeS003G015082F03LogP5 = N3.frac (23792555279796183611929696250750899014597706634241584591256834986187043709925950233297064473695267835205924049) (3891296210413722845628040065351527912472935565733077691453997816116726924397144535640253398517310863856442978940396494140625) := rfl
  have hBridge3 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hInt4 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge8 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge10 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge9.trans hBridge8
  have hInt11 : (3891296210413722845628040065351527912472935565733077691453997816116726924397144535640253398517310863856442978940396494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20328865820149960900748045161482301981165905326476318108578714061974704849923825414449939317990388530552440917067626468338263889817186941191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23792555279796183611929696250750899014597706634241584591256834986187043709925950233297064473695267835205924049 : Int) * (7503920381236749093009 : Int) * (20328865820149960900748045161482301981165905326476318108578714061974704849923825414449939317990388530552440917067626468338263889817186941191650390625 : Int) = (178537440485764605614435683127652942889350690505441697988735875712973816447402951597981554139918510657665033401869476066344490873441 : Int) * 3891296210413722845628040065351527912472935565733077691453997816116726924397144535640253398517310863856442978940396494140625 * 5224188733241819869563025 := rfl
  have hBridge15 : (q11EdgeS003G015082F03LogP5 * (q11EdgeS003G015082F03LogY ^ 2)) = N3.frac (178537440485764605614435683127652942889350690505441697988735875712973816447402951597981554139918510657665033401869476066344490873441) (20328865820149960900748045161482301981165905326476318108578714061974704849923825414449939317990388530552440917067626468338263889817186941191650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20328865820149960900748045161482301981165905326476318108578714061974704849923825414449939317990388530552440917067626468338263889817186941191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20328865820149960900748045161482301981165905326476318108578714061974704849923825414449939317990388530552440917067626468338263889817186941191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178537440485764605614435683127652942889350690505441697988735875712973816447402951597981554139918510657665033401869476066344490873441 : Int) * 20328865820149960900748045161482301981165905326476318108578714061974704849923825414449939317990388530552440917067626468338263889817186941191650390625 = (178537440485764605614435683127652942889350690505441697988735875712973816447402951597981554139918510657665033401869476066344490873441 : Int) * 20328865820149960900748045161482301981165905326476318108578714061974704849923825414449939317990388530552440917067626468338263889817186941191650390625 := rfl
  have hBridge19 : (q11EdgeS003G015082F03LogP5 * (q11EdgeS003G015082F03LogY ^ 2)) = q11EdgeS003G015082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F03LogY ^ 2) 5 q11EdgeS003G015082F03LogP5 q11EdgeS003G015082F03LogP6 q11EdgeS003G015082F03LogP5_exact hBridge19
def q11EdgeS003G015082F03LogPositive : QI := ⟨((1946999486997 : Rat) / 549755813888), ((973499743499 : Rat) / 274877906944)⟩
theorem q11EdgeS003G015082F03LogPositive_exact : logPos q11EdgeS003G015082F03LogArgument q11EdgeS003G015082F03LogK = q11EdgeS003G015082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082F03LogArgument q11EdgeS003G015082F03LogK q11EdgeS003G015082F03LogDown q11EdgeS003G015082F03LogUp q11EdgeS003G015082F03LogY q11EdgeS003G015082F03LogH0 q11EdgeS003G015082F03LogP6 q11EdgeS003G015082F03LogPositive
    q11EdgeS003G015082F03LogDown_exact q11EdgeS003G015082F03LogUp_exact q11EdgeS003G015082F03LogY_exact q11EdgeS003G015082F03LogH0_exact q11EdgeS003G015082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F03LogDown = N3.frac (1186136799529) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082F03LogUp = N3.frac (593068399765) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G015082F03LogY = N3.frac (86625171753) (2285648427305) := rfl
  have hBridge7 : q11EdgeS003G015082F03LogH0 = N3.frac (299773392725208660933153681906216808432306805474359038453259982983765672068914575300406627472594073557367331830932915683640668) (299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125) := rfl
  have hBridge8 : q11EdgeS003G015082F03LogP6 = N3.frac (178537440485764605614435683127652942889350690505441697988735875712973816447402951597981554139918510657665033401869476066344490873441) (20328865820149960900748045161482301981165905326476318108578714061974704849923825414449939317990388530552440917067626468338263889817186941191650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1186136799529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1186136799528 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2285648427305 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2285648427304 rfl
  have hInt15 : (0 : Int) * 2285648427305 ≤ (86625171753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86625171753 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G015082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86625171753 : Int) * (299773392725208660933153681906216808432306805474359038453259982983765672068914575300406627472594073557367331830932915683640668 : Int) * (684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125 : Int) = (25967921631800720986097578947070359468904075698207112343601577488730558753675199937682775675552949922356860818365907779316440277835651004 : Int) * 2285648427305 * 299629808201856659113359085032067649260416038561446982241957831840987973178580129244299511685832936516946109378410530048828125 := rfl
  have hBridge21 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogH0) = N3.frac (25967921631800720986097578947070359468904075698207112343601577488730558753675199937682775675552949922356860818365907779316440277835651004) (684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (25967921631800720986097578947070359468904075698207112343601577488730558753675199937682775675552949922356860818365907779316440277835651004 : Int) * (684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125 : Int) = (51935843263601441972195157894140718937808151396414224687203154977461117507350399875365551351105899844713721636731815558632880555671302008 : Int) * 1 * 684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogH0)) = N3.frac (51935843263601441972195157894140718937808151396414224687203154977461117507350399875365551351105899844713721636731815558632880555671302008) (684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20328865820149960900748045161482301981165905326476318108578714061974704849923825414449939317990388530552440917067626468338263889817186941191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (46464640190720127112052010621395138285842937239747119062199830024551772442919947607586893623817415837963096524924552369686544236514725136093879237929420166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86625171753 : Int) * (178537440485764605614435683127652942889350690505441697988735875712973816447402951597981554139918510657665033401869476066344490873441 : Int) * (46464640190720127112052010621395138285842937239747119062199830024551772442919947607586893623817415837963096524924552369686544236514725136093879237929420166015625 : Int) = (15465836446420374712878799147104820401565903639683033469402199892989218180148176972974297935496309179144194504379425235535214344777167611112073 : Int) * 2285648427305 * 20328865820149960900748045161482301981165905326476318108578714061974704849923825414449939317990388530552440917067626468338263889817186941191650390625 := rfl
  have hBridge31 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogP6) = N3.frac (15465836446420374712878799147104820401565903639683033469402199892989218180148176972974297935496309179144194504379425235535214344777167611112073) (46464640190720127112052010621395138285842937239747119062199830024551772442919947607586893623817415837963096524924552369686544236514725136093879237929420166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2285648427305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (86625171753 : Int) * (86625171753 : Int) * (5224188733241819869563025 : Int) = (7503920381236749093009 : Int) * 2285648427305 * 2285648427305 := rfl
  have hBridge36 : (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) = N3.frac (7503920381236749093009) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G015082F03LogY ^ 2) = (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogY) := pow_two q11EdgeS003G015082F03LogY
  have hBridge38 : (q11EdgeS003G015082F03LogY ^ 2) = N3.frac (7503920381236749093009) (5224188733241819869563025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5224188733241819869563025 - (7503920381236749093009 : Int) * 1) * (5224188733241819869563025 : Int) = (5216684812860583120470016 : Int) * 1 * 5224188733241819869563025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G015082F03LogY ^ 2)) = N3.frac (5216684812860583120470016) (5224188733241819869563025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (46464640190720127112052010621395138285842937239747119062199830024551772442919947607586893623817415837963096524924552369686544236514725136093879237929420166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5224188733241819869563025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (46397899309343581775228670637681336924678406398319280052023086899553817363872402249332986065874931712454920653208094264202780066957819374239996916531200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5216684812860583120470016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15465836446420374712878799147104820401565903639683033469402199892989218180148176972974297935496309179144194504379425235535214344777167611112073 : Int) * 5224188733241819869563025 * (46397899309343581775228670637681336924678406398319280052023086899553817363872402249332986065874931712454920653208094264202780066957819374239996916531200000000000 : Int) = (15465836446420374712878799147104820401565903639683033469402199892989218180148176972974297935496309179144194504379425235535214344777167611112073 : Int) * 46464640190720127112052010621395138285842937239747119062199830024551772442919947607586893623817415837963096524924552369686544236514725136093879237929420166015625 * (5216684812860583120470016 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogP6) / ((1 : Rat) - (q11EdgeS003G015082F03LogY ^ 2))) = N3.frac (15465836446420374712878799147104820401565903639683033469402199892989218180148176972974297935496309179144194504379425235535214344777167611112073) (46397899309343581775228670637681336924678406398319280052023086899553817363872402249332986065874931712454920653208094264202780066957819374239996916531200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (46397899309343581775228670637681336924678406398319280052023086899553817363872402249332986065874931712454920653208094264202780066957819374239996916531200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23198949654671790887614335318840668462339203199159640026011543449776908681936201124666493032937465856227460326604047132101390033478909687119998458265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (15465836446420374712878799147104820401565903639683033469402199892989218180148176972974297935496309179144194504379425235535214344777167611112073 : Int) * (23198949654671790887614335318840668462339203199159640026011543449776908681936201124666493032937465856227460326604047132101390033478909687119998458265600000000000 : Int) = (15465836446420374712878799147104820401565903639683033469402199892989218180148176972974297935496309179144194504379425235535214344777167611112073 : Int) * 1 * 46397899309343581775228670637681336924678406398319280052023086899553817363872402249332986065874931712454920653208094264202780066957819374239996916531200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogP6) / ((1 : Rat) - (q11EdgeS003G015082F03LogY ^ 2)))) = N3.frac (15465836446420374712878799147104820401565903639683033469402199892989218180148176972974297935496309179144194504379425235535214344777167611112073) (23198949654671790887614335318840668462339203199159640026011543449776908681936201124666493032937465856227460326604047132101390033478909687119998458265600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G015082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G015082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G015082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G015082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((593068399765 : Int) * 1099511627776 - (1186136799529 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G015082F03LogUp - q11EdgeS003G015082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1186136799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1186136799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1186136799529 : Int) = (1 : Int) * 1099511627776 * (1186136799529 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G015082F03LogUp - q11EdgeS003G015082F03LogDown) / q11EdgeS003G015082F03LogDown) = N3.frac (1) (1186136799529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23198949654671790887614335318840668462339203199159640026011543449776908681936201124666493032937465856227460326604047132101390033478909687119998458265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (162392647582702536213300347231884679236374422394117480182080804148438360773553407872665451230562260993592222286228329924709730234352367809839989207859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((51935843263601441972195157894140718937808151396414224687203154977461117507350399875365551351105899844713721636731815558632880555671302008 : Int) * 23198949654671790887614335318840668462339203199159640026011543449776908681936201124666493032937465856227460326604047132101390033478909687119998458265600000000000 - (15465836446420374712878799147104820401565903639683033469402199892989218180148176972974297935496309179144194504379425235535214344777167611112073 : Int) * 684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125) * (162392647582702536213300347231884679236374422394117480182080804148438360773553407872665451230562260993592222286228329924709730234352367809839989207859200000000000 : Int) = (12315132945288057383451944655176529275896591648211036563080469781756718324915038279302507254673885279797458809387075938548301219530549258262228552912613433333313 : Int) * 684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125 * 23198949654671790887614335318840668462339203199159640026011543449776908681936201124666493032937465856227460326604047132101390033478909687119998458265600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogP6) / ((1 : Rat) - (q11EdgeS003G015082F03LogY ^ 2))))) = N3.frac (12315132945288057383451944655176529275896591648211036563080469781756718324915038279302507254673885279797458809387075938548301219530549258262228552912613433333313) (162392647582702536213300347231884679236374422394117480182080804148438360773553407872665451230562260993592222286228329924709730234352367809839989207859200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G015082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (162392647582702536213300347231884679236374422394117480182080804148438360773553407872665451230562260993592222286228329924709730234352367809839989207859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (317173139809965891041602240687274764133543793738510703480626570602418673385846499751299709434691916003109809152789706884198691863969468378593728921600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((12315132945288057383451944655176529275896591648211036563080469781756718324915038279302507254673885279797458809387075938548301219530549258262228552912613433333313 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 162392647582702536213300347231884679236374422394117480182080804148438360773553407872665451230562260993592222286228329924709730234352367809839989207859200000000000) * (317173139809965891041602240687274764133543793738510703480626570602418673385846499751299709434691916003109809152789706884198691863969468378593728921600000000000000000000 : Int) = (1123291332076881762983687615672500857369023523430928305842481018019309533367067051004765590787705057655420384262205485092954955195419364603035615206328167753684795626661 : Int) * 162392647582702536213300347231884679236374422394117480182080804148438360773553407872665451230562260993592222286228329924709730234352367809839989207859200000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogP6) / ((1 : Rat) - (q11EdgeS003G015082F03LogY ^ 2))))) + ((q11EdgeS003G015082F03LogK : Rat) * L2.lo)) = N3.frac (1123291332076881762983687615672500857369023523430928305842481018019309533367067051004765590787705057655420384262205485092954955195419364603035615206328167753684795626661) (317173139809965891041602240687274764133543793738510703480626570602418673385846499751299709434691916003109809152789706884198691863969468378593728921600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23198949654671790887614335318840668462339203199159640026011543449776908681936201124666493032937465856227460326604047132101390033478909687119998458265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (32478529516540507242660069446376935847274884478823496036416160829687672154710681574533090246112452198718444457245665984941946046870473561967997841571840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((51935843263601441972195157894140718937808151396414224687203154977461117507350399875365551351105899844713721636731815558632880555671302008 : Int) * 23198949654671790887614335318840668462339203199159640026011543449776908681936201124666493032937465856227460326604047132101390033478909687119998458265600000000000 + (15465836446420374712878799147104820401565903639683033469402199892989218180148176972974297935496309179144194504379425235535214344777167611112073 : Int) * 684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125) * (32478529516540507242660069446376935847274884478823496036416160829687672154710681574533090246112452198718444457245665984941946046870473561967997841571840000000000 : Int) = (2463026589057611519994730981012355051239955941535704437000624147463837379309167356230312355349672580287525981267080889313404856168500511151045875958591997780467 : Int) * 684848399890272462883490688419279188024438264927969529566469181331481813733041194320156817021103520598927779382202539126755448764501953125 * 23198949654671790887614335318840668462339203199159640026011543449776908681936201124666493032937465856227460326604047132101390033478909687119998458265600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogP6) / ((1 : Rat) - (q11EdgeS003G015082F03LogY ^ 2))))) = N3.frac (2463026589057611519994730981012355051239955941535704437000624147463837379309167356230312355349672580287525981267080889313404856168500511151045875958591997780467) (32478529516540507242660069446376935847274884478823496036416160829687672154710681574533090246112452198718444457245665984941946046870473561967997841571840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (32478529516540507242660069446376935847274884478823496036416160829687672154710681574533090246112452198718444457245665984941946046870473561967997841571840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1186136799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (32478529516540507242660069446376935847274884478823496036416160829687672154710681574533090246112452198718444457245665984941946046870473561967997841571840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2463026589057611519994730981012355051239955941535704437000624147463837379309167356230312355349672580287525981267080889313404856168500511151045875958591997780467 : Int) * 1186136799529 + (1 : Int) * 32478529516540507242660069446376935847274884478823496036416160829687672154710681574533090246112452198718444457245665984941946046870473561967997841571840000000000) * (32478529516540507242660069446376935847274884478823496036416160829687672154710681574533090246112452198718444457245665984941946046870473561967997841571840000000000 : Int) = (2463026589084993293774481615756106883583985777623171698176586798694534015278429744595830790065375080199178945458991123100633602548114300717028963615551997780467 : Int) * 32478529516540507242660069446376935847274884478823496036416160829687672154710681574533090246112452198718444457245665984941946046870473561967997841571840000000000 * 1186136799529 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogP6) / ((1 : Rat) - (q11EdgeS003G015082F03LogY ^ 2))))) + ((q11EdgeS003G015082F03LogUp - q11EdgeS003G015082F03LogDown) / q11EdgeS003G015082F03LogDown)) = N3.frac (2463026589084993293774481615756106883583985777623171698176586798694534015278429744595830790065375080199178945458991123100633602548114300717028963615551997780467) (32478529516540507242660069446376935847274884478823496036416160829687672154710681574533090246112452198718444457245665984941946046870473561967997841571840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G015082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (32478529516540507242660069446376935847274884478823496036416160829687672154710681574533090246112452198718444457245665984941946046870473561967997841571840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (317173139809965891041602240687274764133543793738510703480626570602418673385846499751299709434691916003109809152789706884198691863969468378593728921600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2463026589084993293774481615756106883583985777623171698176586798694534015278429744595830790065375080199178945458991123100633602548114300717028963615551997780467 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 32478529516540507242660069446376935847274884478823496036416160829687672154710681574533090246112452198718444457245665984941946046870473561967997841571840000000000) * (317173139809965891041602240687274764133543793738510703480626570602418673385846499751299709434691916003109809152789706884198691863969468378593728921600000000000000000000 : Int) = (1123291332077149163542735323995777259367245865181053784990887924901509805149073915193083634732081536484642577961542772167022978446671637835352929496048691961923510365019 : Int) * 32478529516540507242660069446376935847274884478823496036416160829687672154710681574533090246112452198718444457245665984941946046870473561967997841571840000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogP6) / ((1 : Rat) - (q11EdgeS003G015082F03LogY ^ 2))))) + ((q11EdgeS003G015082F03LogUp - q11EdgeS003G015082F03LogDown) / q11EdgeS003G015082F03LogDown)) + ((q11EdgeS003G015082F03LogK : Rat) * L2.hi)) = N3.frac (1123291332077149163542735323995777259367245865181053784990887924901509805149073915193083634732081536484642577961542772167022978446671637835352929496048691961923510365019) (317173139809965891041602240687274764133543793738510703480626570602418673385846499751299709434691916003109809152789706884198691863969468378593728921600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (317173139809965891041602240687274764133543793738510703480626570602418673385846499751299709434691916003109809152789706884198691863969468378593728921600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3893998973994 : Int) * 317173139809965891041602240687274764133543793738510703480626570602418673385846499751299709434691916003109809152789706884198691863969468378593728921600000000000000000000 ≤ (1123291332076881762983687615672500857369023523430928305842481018019309533367067051004765590787705057655420384262205485092954955195419364603035615206328167753684795626661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60934144347871637064333658582775750147816980473244590719495772706015248448586353623255324503570655428696720436900767626628471249718173138497758023163061491922093735936 rfl
  have hInt114 : (1123291332076881762983687615672500857369023523430928305842481018019309533367067051004765590787705057655420384262205485092954955195419364603035615206328167753684795626661 : Int) * 1099511627776 < ((3893998973994 : Int)+1) * 317173139809965891041602240687274764133543793738510703480626570602418673385846499751299709434691916003109809152789706884198691863969468378593728921600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256238995462094253977268582104499013985726813265266112761130797896403424937260146128044384931121260574413088715888939257570220614251295240095970898436938508077906264063 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogP6) / ((1 : Rat) - (q11EdgeS003G015082F03LogY ^ 2))))) + ((q11EdgeS003G015082F03LogK : Rat) * L2.lo))) = N3.frac (3893998973994) 1099511627776 := root129_rdn_cert (3893998973994 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (317173139809965891041602240687274764133543793738510703480626570602418673385846499751299709434691916003109809152789706884198691863969468378593728921600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3893998973996 : Int)-1) * 317173139809965891041602240687274764133543793738510703480626570602418673385846499751299709434691916003109809152789706884198691863969468378593728921600000000000000000000 < (1123291332077149163542735323995777259367245865181053784990887924901509805149073915193083634732081536484642577961542772167022978446671637835352929496048691961923510365019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37771028484663928990831808529487022065303417451558350488147109567564046765673354745637453954175649769498554544447583877432551471271947999102865418125893446048619167743 rfl
  have hInt118 : (1123291332077149163542735323995777259367245865181053784990887924901509805149073915193083634732081536484642577961542772167022978446671637835352929496048691961923510365019 : Int) * 1099511627776 ≤ (3893998973996 : Int) * 317173139809965891041602240687274764133543793738510703480626570602418673385846499751299709434691916003109809152789706884198691863969468378593728921600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279402111325301962050770432157787742068240376286952352992479461034854626620173145005662255480516266233611254608342123006766140392697520379490863503474106553951380832256 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogP6) / ((1 : Rat) - (q11EdgeS003G015082F03LogY ^ 2))))) + ((q11EdgeS003G015082F03LogUp - q11EdgeS003G015082F03LogDown) / q11EdgeS003G015082F03LogDown)) + ((q11EdgeS003G015082F03LogK : Rat) * L2.hi))) = N3.frac (3893998973996) 1099511627776 := root129_rup_cert (3893998973996 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G015082F03LogPositive.lo = N3.frac (1946999486997) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G015082F03LogPositive.hi = N3.frac (973499743499) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3893998973994 : Int) * 549755813888 = (1946999486997 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogP6) / ((1 : Rat) - (q11EdgeS003G015082F03LogY ^ 2))))) + ((q11EdgeS003G015082F03LogK : Rat) * L2.lo))) = q11EdgeS003G015082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3893998973996 : Int) * 274877906944 = (973499743499 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082F03LogY * q11EdgeS003G015082F03LogP6) / ((1 : Rat) - (q11EdgeS003G015082F03LogY ^ 2))))) + ((q11EdgeS003G015082F03LogUp - q11EdgeS003G015082F03LogDown) / q11EdgeS003G015082F03LogDown)) + ((q11EdgeS003G015082F03LogK : Rat) * L2.hi))) = q11EdgeS003G015082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G015082F03LogValue : QI := ⟨((1946999486997 : Rat) / 549755813888), ((973499743499 : Rat) / 274877906944)⟩
theorem q11EdgeS003G015082F03LogValue_exact : logI q11EdgeS003G015082F03LogArgument = q11EdgeS003G015082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082F03LogArgument q11EdgeS003G015082F03LogK q11EdgeS003G015082F03LogPositive q11EdgeS003G015082F03LogValue q11EdgeS003G015082F03LogK_exact q11EdgeS003G015082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F03LogArgument = N3.frac (888816489117196255478785936346387491748543161) (25747031906735761170500941393434354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt7 : (0 : Int) * 25747031906735761170500941393434354025000000 < (888816489117196255478785936346387491748543161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 888816489117196255478785936346387491748543160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082F03LogPositive.lo = N3.frac (1946999486997) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G015082F03LogPositive.hi = N3.frac (973499743499) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G015082F03LogValue.lo = N3.frac (1946999486997) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G015082F03LogValue.hi = N3.frac (973499743499) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1946999486997 : Int) * 549755813888 = (1946999486997 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G015082F03LogPositive.lo = q11EdgeS003G015082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (973499743499 : Int) * 274877906944 = (973499743499 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G015082F03LogPositive.hi = q11EdgeS003G015082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082F03AtanMagnitude : Rat := ((29780398788651995679381 : Rat) / 1394394888850000000000)
def q11EdgeS003G015082F03AtanReduced : Rat := ((1394394888850000000000 : Rat) / 29780398788651995679381)
def q11EdgeS003G015082F03AtanRatio : Rat := ((1394394888850000000000 : Rat) / 29780398788651995679381)
def q11EdgeS003G015082F03AtanDown : Rat := ((25740981591 : Rat) / 549755813888)
def q11EdgeS003G015082F03AtanUp : Rat := ((51481963183 : Rat) / 1099511627776)
def q11EdgeS003G015082F03AtanIndex : Nat := 0
theorem q11EdgeS003G015082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082F03AtanArgument = q11EdgeS003G015082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082F03AtanArgument = N3.frac (29780398788651995679381) (1394394888850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (0 : Int) * 1394394888850000000000 ≤ (29780398788651995679381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29780398788651995679381 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082F03AtanMagnitude = N3.frac (29780398788651995679381) (1394394888850000000000) := rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29780398788651995679381 : Int) * 1394394888850000000000 = (29780398788651995679381 : Int) * 1394394888850000000000 := rfl
  have hBridge11 : q11EdgeS003G015082F03AtanArgument = q11EdgeS003G015082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082F03AtanMagnitude = q11EdgeS003G015082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G015082F03AtanMagnitude = N3.frac (29780398788651995679381) (1394394888850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (1 : Int) * 1394394888850000000000 < (29780398788651995679381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28386003899801995679380 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29780398788651995679381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29780398788651995679381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1394394888850000000000 * (29780398788651995679381 : Int) = (1394394888850000000000 : Int) * 1 * (29780398788651995679381 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082F03AtanMagnitude) = N3.frac (1394394888850000000000) (29780398788651995679381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082F03AtanReduced = N3.frac (1394394888850000000000) (29780398788651995679381) := rfl
  have hInt14 : (29780398788651995679381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29780398788651995679381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1394394888850000000000 : Int) * 29780398788651995679381 = (1394394888850000000000 : Int) * 29780398788651995679381 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082F03AtanMagnitude) = q11EdgeS003G015082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082F03AtanIndex_exact : atIdx q11EdgeS003G015082F03AtanReduced = q11EdgeS003G015082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G015082F03AtanReduced = N3.frac (1394394888850000000000) (29780398788651995679381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29780398788651995679381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29780398788651995679380 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1394394888850000000000 : Int) * 8 < (1 : Int) * 29780398788651995679381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18625239677851995679380 rfl
  have hBridge13 : q11EdgeS003G015082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G015082F03AtanIndex]
theorem q11EdgeS003G015082F03AtanRatio_exact : (q11EdgeS003G015082F03AtanReduced - (q11EdgeS003G015082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082F03AtanReduced * ((q11EdgeS003G015082F03AtanIndex : Rat) / 4)) = q11EdgeS003G015082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G015082F03AtanReduced = N3.frac (1394394888850000000000) (29780398788651995679381) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G015082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G015082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G015082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29780398788651995679381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29780398788651995679381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1394394888850000000000 : Int) * 1 - (0 : Int) * 29780398788651995679381) * (29780398788651995679381 : Int) = (1394394888850000000000 : Int) * 29780398788651995679381 * 1 := rfl
  have hBridge16 : (q11EdgeS003G015082F03AtanReduced - ((q11EdgeS003G015082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1394394888850000000000) (29780398788651995679381) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29780398788651995679381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394394888850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29780398788651995679381 * 1 := rfl
  have hBridge22 : (q11EdgeS003G015082F03AtanReduced * ((q11EdgeS003G015082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082F03AtanReduced * ((q11EdgeS003G015082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29780398788651995679381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29780398788651995679381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1394394888850000000000 : Int) * 1 * (29780398788651995679381 : Int) = (1394394888850000000000 : Int) * 29780398788651995679381 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082F03AtanReduced - ((q11EdgeS003G015082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082F03AtanReduced * ((q11EdgeS003G015082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1394394888850000000000) (29780398788651995679381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082F03AtanRatio = N3.frac (1394394888850000000000) (29780398788651995679381) := rfl
  have hInt35 : (29780398788651995679381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29780398788651995679381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1394394888850000000000 : Int) * 29780398788651995679381 = (1394394888850000000000 : Int) * 29780398788651995679381 := rfl
  have hBridge38 : ((q11EdgeS003G015082F03AtanReduced - ((q11EdgeS003G015082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082F03AtanReduced * ((q11EdgeS003G015082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082F03AtanDown_exact : rdn q11EdgeS003G015082F03AtanRatio = q11EdgeS003G015082F03AtanDown := by
  have hBridge1 : q11EdgeS003G015082F03AtanRatio = N3.frac (1394394888850000000000) (29780398788651995679381) := rfl
  have hInt2 : 0 < (29780398788651995679381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51481963182 : Int) * 29780398788651995679381 ≤ (1394394888850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19338651720884281449658 rfl
  have hInt4 : (1394394888850000000000 : Int) * 1099511627776 < ((51481963182 : Int)+1) * 29780398788651995679381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10441747067767714229722 rfl
  have hBridge5 : (rdn q11EdgeS003G015082F03AtanRatio) = N3.frac (51481963182) 1099511627776 := root129_rdn_cert (51481963182 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51481963182 : Int) * 549755813888 = (25740981591 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082F03AtanRatio) = q11EdgeS003G015082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082F03AtanUp_exact : rup q11EdgeS003G015082F03AtanRatio = q11EdgeS003G015082F03AtanUp := by
  have hBridge1 : q11EdgeS003G015082F03AtanRatio = N3.frac (1394394888850000000000) (29780398788651995679381) := rfl
  have hInt2 : 0 < (29780398788651995679381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51481963183 : Int)-1) * 29780398788651995679381 < (1394394888850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19338651720884281449657 rfl
  have hInt4 : (1394394888850000000000 : Int) * 1099511627776 ≤ (51481963183 : Int) * 29780398788651995679381 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10441747067767714229723 rfl
  have hBridge5 : (rup q11EdgeS003G015082F03AtanRatio) = N3.frac (51481963183) 1099511627776 := root129_rup_cert (51481963183 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082F03AtanUp = N3.frac (51481963183) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51481963183 : Int) * 1099511627776 = (51481963183 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082F03AtanRatio) = q11EdgeS003G015082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082F03AtanH0 : Rat := ((970156871145013953104775458799257907580034122980677817619671130364023421835969768773919125899168886970266265044133794413 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G015082F03AtanH1 : Rat := ((3208105329173372948113397852247165719016471989102386796986381323922827239945553907817004156268201 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G015082F03AtanH2 : Rat := ((2122414706205503268888930666565257398709554664158597619759637711094161613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G015082F03AtanH3 : Rat := ((1003072130493085299377761434037445133818311526631 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G015082F03AtanH4 : Rat := ((3318582620740816422420455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G015082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082F03AtanP1 : Rat := ((662598133268200891281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G015082F03AtanP2 : Rat := ((439036286210504508735384874829922781820961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G015082F03AtanP3 : Rat := ((290904623680083855742505728326244801380687012238601644367941041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G015082F03AtanP4 : Rat := ((192752860609512031447188012649734086669145940640738676151421614873270434099058963521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G015082F03AtanP5 : Rat := ((127717685621968403090377549022322914047274073485393712401732820472893317262355462574643094552704265960401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G015082F03AtanP6 : Rat := ((84625500078451204788834078789766671613422550543194738084593196611501414705873352274902325563922633676004394690723417652163681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G015082F03AtanH6_exact : hsum (-q11EdgeS003G015082F03AtanDown ^ 2) 6 0 = q11EdgeS003G015082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge8 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (-662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082F03AtanH5_exact : hsum (-q11EdgeS003G015082F03AtanDown ^ 2) 5 1 = q11EdgeS003G015082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge8 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (-662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-662598133268200891281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH6)) = q11EdgeS003G015082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F03AtanDown ^ 2) 5 0 q11EdgeS003G015082F03AtanH6 q11EdgeS003G015082F03AtanH5 q11EdgeS003G015082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_be686165b0e7d6b0 : q11EdgeS003G015082F03AtanH4 = N3.frac (3318582620740816422420455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanH4_exact : hsum (-q11EdgeS003G015082F03AtanDown ^ 2) 4 2 = q11EdgeS003G015082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge8 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (-662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F03AtanH4 = N3.frac (3318582620740816422420455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_be686165b0e7d6b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-662598133268200891281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-662598133268200891281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH5) = N3.frac (-662598133268200891281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-662598133268200891281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318582620740816422420455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH5)) = N3.frac (3318582620740816422420455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318582620740816422420455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318582620740816422420455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH5)) = q11EdgeS003G015082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F03AtanDown ^ 2) 4 1 q11EdgeS003G015082F03AtanH5 q11EdgeS003G015082F03AtanH4 q11EdgeS003G015082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_12db8557fb5e9041 : q11EdgeS003G015082F03AtanH3 = N3.frac (1003072130493085299377761434037445133818311526631) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanH3_exact : hsum (-q11EdgeS003G015082F03AtanDown ^ 2) 3 3 = q11EdgeS003G015082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge8 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (-662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F03AtanH3 = N3.frac (1003072130493085299377761434037445133818311526631) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_12db8557fb5e9041
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F03AtanH4 = N3.frac (3318582620740816422420455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_be686165b0e7d6b0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-662598133268200891281 : Int) * (3318582620740816422420455 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-244320738844350983895984064999920313591728095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH4) = N3.frac (-244320738844350983895984064999920313591728095) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-244320738844350983895984064999920313591728095 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003072130493085299377761434037445133818311526631 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH4)) = N3.frac (1003072130493085299377761434037445133818311526631) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003072130493085299377761434037445133818311526631 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003072130493085299377761434037445133818311526631 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH4)) = q11EdgeS003G015082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F03AtanDown ^ 2) 3 2 q11EdgeS003G015082F03AtanH4 q11EdgeS003G015082F03AtanH3 q11EdgeS003G015082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_daf50ea607b941f8 : q11EdgeS003G015082F03AtanH2 = N3.frac (2122414706205503268888930666565257398709554664158597619759637711094161613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanH2_exact : hsum (-q11EdgeS003G015082F03AtanDown ^ 2) 2 4 = q11EdgeS003G015082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge8 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (-662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F03AtanH2 = N3.frac (2122414706205503268888930666565257398709554664158597619759637711094161613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_daf50ea607b941f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F03AtanH3 = N3.frac (1003072130493085299377761434037445133818311526631) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_12db8557fb5e9041
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-662598133268200891281 : Int) * (1003072130493085299377761434037445133818311526631 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-664633721198075528194827803213288129077379853976287846083949967204311 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH3) = N3.frac (-664633721198075528194827803213288129077379853976287846083949967204311) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-664633721198075528194827803213288129077379853976287846083949967204311 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122414706205503268888930666565257398709554664158597619759637711094161613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH3)) = N3.frac (2122414706205503268888930666565257398709554664158597619759637711094161613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122414706205503268888930666565257398709554664158597619759637711094161613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122414706205503268888930666565257398709554664158597619759637711094161613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH3)) = q11EdgeS003G015082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F03AtanDown ^ 2) 2 3 q11EdgeS003G015082F03AtanH3 q11EdgeS003G015082F03AtanH2 q11EdgeS003G015082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fe6084c2bcd6bcf2 : q11EdgeS003G015082F03AtanH1 = N3.frac (3208105329173372948113397852247165719016471989102386796986381323922827239945553907817004156268201) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanH1_exact : hsum (-q11EdgeS003G015082F03AtanDown ^ 2) 1 5 = q11EdgeS003G015082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge8 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (-662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F03AtanH1 = N3.frac (3208105329173372948113397852247165719016471989102386796986381323922827239945553907817004156268201) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fe6084c2bcd6bcf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F03AtanH2 = N3.frac (2122414706205503268888930666565257398709554664158597619759637711094161613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_daf50ea607b941f8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-662598133268200891281 : Int) * (2122414706205503268888930666565257398709554664158597619759637711094161613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1406308022352743496163420182295755278417202991016010938928906363685964843079181455322056596253 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH2) = N3.frac (-1406308022352743496163420182295755278417202991016010938928906363685964843079181455322056596253) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1406308022352743496163420182295755278417202991016010938928906363685964843079181455322056596253 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3208105329173372948113397852247165719016471989102386796986381323922827239945553907817004156268201 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH2)) = N3.frac (3208105329173372948113397852247165719016471989102386796986381323922827239945553907817004156268201) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3208105329173372948113397852247165719016471989102386796986381323922827239945553907817004156268201 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3208105329173372948113397852247165719016471989102386796986381323922827239945553907817004156268201 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH2)) = q11EdgeS003G015082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F03AtanDown ^ 2) 1 4 q11EdgeS003G015082F03AtanH2 q11EdgeS003G015082F03AtanH1 q11EdgeS003G015082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_088e46b23a4c4c64 : q11EdgeS003G015082F03AtanH0 = N3.frac (970156871145013953104775458799257907580034122980677817619671130364023421835969768773919125899168886970266265044133794413) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanH0_exact : hsum (-q11EdgeS003G015082F03AtanDown ^ 2) 0 6 = q11EdgeS003G015082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge8 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (-662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F03AtanH0 = N3.frac (970156871145013953104775458799257907580034122980677817619671130364023421835969768773919125899168886970266265044133794413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_088e46b23a4c4c64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F03AtanH1 = N3.frac (3208105329173372948113397852247165719016471989102386796986381323922827239945553907817004156268201) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fe6084c2bcd6bcf2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-662598133268200891281 : Int) * (3208105329173372948113397852247165719016471989102386796986381323922827239945553907817004156268201 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-708561534146014685780089268280736577130652643590788278574819116591162613721500691328394621195434419209048637026151827 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH1) = N3.frac (-708561534146014685780089268280736577130652643590788278574819116591162613721500691328394621195434419209048637026151827) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-708561534146014685780089268280736577130652643590788278574819116591162613721500691328394621195434419209048637026151827 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970156871145013953104775458799257907580034122980677817619671130364023421835969768773919125899168886970266265044133794413 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH1)) = N3.frac (970156871145013953104775458799257907580034122980677817619671130364023421835969768773919125899168886970266265044133794413) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970156871145013953104775458799257907580034122980677817619671130364023421835969768773919125899168886970266265044133794413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970156871145013953104775458799257907580034122980677817619671130364023421835969768773919125899168886970266265044133794413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082F03AtanDown ^ 2)) * q11EdgeS003G015082F03AtanH1)) = q11EdgeS003G015082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F03AtanDown ^ 2) 0 5 q11EdgeS003G015082F03AtanH1 q11EdgeS003G015082F03AtanH0 q11EdgeS003G015082F03AtanH1_exact hBridge33
theorem q11EdgeS003G015082F03AtanP0_exact : (q11EdgeS003G015082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G015082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9d87587396a0bc19 : q11EdgeS003G015082F03AtanP1 = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanP1_exact : (q11EdgeS003G015082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G015082F03AtanP1 = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9d87587396a0bc19
  have hBridge2 : q11EdgeS003G015082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge10 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (662598133268200891281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F03AtanP0 * (q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (662598133268200891281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (662598133268200891281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F03AtanP0 * (q11EdgeS003G015082F03AtanDown ^ 2)) = q11EdgeS003G015082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F03AtanDown ^ 2) 0 q11EdgeS003G015082F03AtanP0 q11EdgeS003G015082F03AtanP1 q11EdgeS003G015082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8b0235a455a10126 : q11EdgeS003G015082F03AtanP2 = N3.frac (439036286210504508735384874829922781820961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanP2_exact : (q11EdgeS003G015082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G015082F03AtanP2 = N3.frac (439036286210504508735384874829922781820961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8b0235a455a10126
  have hBridge2 : q11EdgeS003G015082F03AtanP1 = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9d87587396a0bc19
  have hBridge3 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge10 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (662598133268200891281 : Int) * (662598133268200891281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (439036286210504508735384874829922781820961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F03AtanP1 * (q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (439036286210504508735384874829922781820961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (439036286210504508735384874829922781820961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (439036286210504508735384874829922781820961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F03AtanP1 * (q11EdgeS003G015082F03AtanDown ^ 2)) = q11EdgeS003G015082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F03AtanDown ^ 2) 1 q11EdgeS003G015082F03AtanP1 q11EdgeS003G015082F03AtanP2 q11EdgeS003G015082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_34fc79ae02d00f71 : q11EdgeS003G015082F03AtanP3 = N3.frac (290904623680083855742505728326244801380687012238601644367941041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanP3_exact : (q11EdgeS003G015082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G015082F03AtanP3 = N3.frac (290904623680083855742505728326244801380687012238601644367941041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_34fc79ae02d00f71
  have hBridge2 : q11EdgeS003G015082F03AtanP2 = N3.frac (439036286210504508735384874829922781820961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8b0235a455a10126
  have hBridge3 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge10 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (439036286210504508735384874829922781820961 : Int) * (662598133268200891281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (290904623680083855742505728326244801380687012238601644367941041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F03AtanP2 * (q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (290904623680083855742505728326244801380687012238601644367941041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290904623680083855742505728326244801380687012238601644367941041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (290904623680083855742505728326244801380687012238601644367941041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F03AtanP2 * (q11EdgeS003G015082F03AtanDown ^ 2)) = q11EdgeS003G015082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F03AtanDown ^ 2) 2 q11EdgeS003G015082F03AtanP2 q11EdgeS003G015082F03AtanP3 q11EdgeS003G015082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_177a1a550a2f31eb : q11EdgeS003G015082F03AtanP4 = N3.frac (192752860609512031447188012649734086669145940640738676151421614873270434099058963521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanP4_exact : (q11EdgeS003G015082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G015082F03AtanP4 = N3.frac (192752860609512031447188012649734086669145940640738676151421614873270434099058963521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_177a1a550a2f31eb
  have hBridge2 : q11EdgeS003G015082F03AtanP3 = N3.frac (290904623680083855742505728326244801380687012238601644367941041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_34fc79ae02d00f71
  have hBridge3 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge10 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (290904623680083855742505728326244801380687012238601644367941041 : Int) * (662598133268200891281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (192752860609512031447188012649734086669145940640738676151421614873270434099058963521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F03AtanP3 * (q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (192752860609512031447188012649734086669145940640738676151421614873270434099058963521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192752860609512031447188012649734086669145940640738676151421614873270434099058963521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (192752860609512031447188012649734086669145940640738676151421614873270434099058963521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F03AtanP3 * (q11EdgeS003G015082F03AtanDown ^ 2)) = q11EdgeS003G015082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F03AtanDown ^ 2) 3 q11EdgeS003G015082F03AtanP3 q11EdgeS003G015082F03AtanP4 q11EdgeS003G015082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8e72cecc2005a399 : q11EdgeS003G015082F03AtanP5 = N3.frac (127717685621968403090377549022322914047274073485393712401732820472893317262355462574643094552704265960401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanP5_exact : (q11EdgeS003G015082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G015082F03AtanP5 = N3.frac (127717685621968403090377549022322914047274073485393712401732820472893317262355462574643094552704265960401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e72cecc2005a399
  have hBridge2 : q11EdgeS003G015082F03AtanP4 = N3.frac (192752860609512031447188012649734086669145940640738676151421614873270434099058963521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_177a1a550a2f31eb
  have hBridge3 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge10 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192752860609512031447188012649734086669145940640738676151421614873270434099058963521 : Int) * (662598133268200891281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (127717685621968403090377549022322914047274073485393712401732820472893317262355462574643094552704265960401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F03AtanP4 * (q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (127717685621968403090377549022322914047274073485393712401732820472893317262355462574643094552704265960401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127717685621968403090377549022322914047274073485393712401732820472893317262355462574643094552704265960401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (127717685621968403090377549022322914047274073485393712401732820472893317262355462574643094552704265960401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F03AtanP4 * (q11EdgeS003G015082F03AtanDown ^ 2)) = q11EdgeS003G015082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F03AtanDown ^ 2) 4 q11EdgeS003G015082F03AtanP4 q11EdgeS003G015082F03AtanP5 q11EdgeS003G015082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5956cddbe40c1ce3 : q11EdgeS003G015082F03AtanP6 = N3.frac (84625500078451204788834078789766671613422550543194738084593196611501414705873352274902325563922633676004394690723417652163681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanP6_exact : (q11EdgeS003G015082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G015082F03AtanP6 = N3.frac (84625500078451204788834078789766671613422550543194738084593196611501414705873352274902325563922633676004394690723417652163681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5956cddbe40c1ce3
  have hBridge2 : q11EdgeS003G015082F03AtanP5 = N3.frac (127717685621968403090377549022322914047274073485393712401732820472893317262355462574643094552704265960401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e72cecc2005a399
  have hBridge3 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25740981591 : Int) * (25740981591 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (662598133268200891281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F03AtanDown ^ 2) = (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanDown) := pow_two q11EdgeS003G015082F03AtanDown
  have hBridge10 : (q11EdgeS003G015082F03AtanDown ^ 2) = N3.frac (662598133268200891281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127717685621968403090377549022322914047274073485393712401732820472893317262355462574643094552704265960401 : Int) * (662598133268200891281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (84625500078451204788834078789766671613422550543194738084593196611501414705873352274902325563922633676004394690723417652163681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F03AtanP5 * (q11EdgeS003G015082F03AtanDown ^ 2)) = N3.frac (84625500078451204788834078789766671613422550543194738084593196611501414705873352274902325563922633676004394690723417652163681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84625500078451204788834078789766671613422550543194738084593196611501414705873352274902325563922633676004394690723417652163681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (84625500078451204788834078789766671613422550543194738084593196611501414705873352274902325563922633676004394690723417652163681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F03AtanP5 * (q11EdgeS003G015082F03AtanDown ^ 2)) = q11EdgeS003G015082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F03AtanDown ^ 2) 5 q11EdgeS003G015082F03AtanP5 q11EdgeS003G015082F03AtanP6 q11EdgeS003G015082F03AtanP5_exact hBridge19
def q11EdgeS003G015082F03AtanSeries : QI := ⟨((7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357 : Rat) / (385 * 2 ^ 507)), ((7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS003G015082F03AtanShifted : QI := ⟨((7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357 : Rat) / (385 * 2 ^ 507)), ((7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS003G015082F03AtanPositive : QI := ⟨((4689060533333735869492431319872378742519507064364484826523381941002456294240436328998310618845032342922046527426969200490542239909652057175285946194906056712983725989113 : Rat) / (7343292236328125 * 2 ^ 507)), ((4689060533336534201057309147630448106218413463173269091566372435347754999269611972303222165730689464413781820200141981997410077722554631403935737280427354756203104445191 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS003G015082F03AtanValue : QI := ⟨((837832217901 : Rat) / 549755813888), ((418916108951 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3c92b9650150424b : q11EdgeS003G015082F03AtanSeries.lo = N3.frac (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57ecaf5eb2b70fda : q11EdgeS003G015082F03AtanSeries.hi = N3.frac (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanSeries_exact : atser q11EdgeS003G015082F03AtanRatio = q11EdgeS003G015082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082F03AtanRatio q11EdgeS003G015082F03AtanDown q11EdgeS003G015082F03AtanUp q11EdgeS003G015082F03AtanH0 q11EdgeS003G015082F03AtanP6 q11EdgeS003G015082F03AtanSeries
    q11EdgeS003G015082F03AtanDown_exact q11EdgeS003G015082F03AtanUp_exact q11EdgeS003G015082F03AtanH0_exact q11EdgeS003G015082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F03AtanDown = N3.frac (25740981591) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G015082F03AtanUp = N3.frac (51481963183) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G015082F03AtanH0 = N3.frac (970156871145013953104775458799257907580034122980677817619671130364023421835969768773919125899168886970266265044133794413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_088e46b23a4c4c64
  have hBridge7 : q11EdgeS003G015082F03AtanP6 = N3.frac (84625500078451204788834078789766671613422550543194738084593196611501414705873352274902325563922633676004394690723417652163681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5956cddbe40c1ce3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25740981591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25740981591 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G015082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (25740981591 : Int) * (970156871145013953104775458799257907580034122980677817619671130364023421835969768773919125899168886970266265044133794413 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (24972790160525963258308162379140276763478837718797457752050010006174488030172525239641978860693317641701583692869374804526011651083 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanH0) = N3.frac (24972790160525963258308162379140276763478837718797457752050010006174488030172525239641978860693317641701583692869374804526011651083) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25740981591 : Int) * (84625500078451204788834078789766671613422550543194738084593196611501414705873352274902325563922633676004394690723417652163681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2178343439648581518261149064480827453186452142036642803363580074700501494814342640485718733664021207202265782169009632256949753939796471 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanP6) = N3.frac (2178343439648581518261149064480827453186452142036642803363580074700501494814342640485718733664021207202265782169009632256949753939796471) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2178343439648581518261149064480827453186452142036642803363580074700501494814342640485718733664021207202265782169009632256949753939796471 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (167564879972967809097011466498525188706650164772049446412583082669269345754949433883516825666463169784789675551462279404380750303061267 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanP6) / (13 : Rat)) = N3.frac (167564879972967809097011466498525188706650164772049446412583082669269345754949433883516825666463169784789675551462279404380750303061267) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((24972790160525963258308162379140276763478837718797457752050010006174488030172525239641978860693317641701583692869374804526011651083 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (167564879972967809097011466498525188706650164772049446412583082669269345754949433883516825666463169784789675551462279404380750303061267 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanH0) - ((q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanP6) / (13 : Rat))) = N3.frac (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((24972790160525963258308162379140276763478837718797457752050010006174488030172525239641978860693317641701583692869374804526011651083 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (167564879972967809097011466498525188706650164772049446412583082669269345754949433883516825666463169784789675551462279404380750303061267 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7547562703219499316834651046091362680505217399903563598391792115245185864114598110321311137074224706234989024805017870685526245809731479825959191467884947 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanH0) + ((q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanP6) / (13 : Rat))) = N3.frac (7547562703219499316834651046091362680505217399903563598391792115245185864114598110321311137074224706234989024805017870685526245809731479825959191467884947) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51481963183 : Int) * 549755813888 - (25740981591 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G015082F03AtanUp - q11EdgeS003G015082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((7547562703219499316834651046091362680505217399903563598391792115245185864114598110321311137074224706234989024805017870685526245809731479825959191467884947 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanH0) + ((q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G015082F03AtanUp - q11EdgeS003G015082F03AtanDown)) = N3.frac (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G015082F03AtanSeries.lo = N3.frac (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c92b9650150424b
  have hBridge52 : q11EdgeS003G015082F03AtanSeries.hi = N3.frac (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57ecaf5eb2b70fda
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanH0) - ((q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanP6) / (13 : Rat))) = q11EdgeS003G015082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanH0) + ((q11EdgeS003G015082F03AtanDown * q11EdgeS003G015082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G015082F03AtanUp - q11EdgeS003G015082F03AtanDown)) = q11EdgeS003G015082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_87cbc24ca3ef6818 : q11EdgeS003G015082F03AtanShifted.lo = N3.frac (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7b6b1465634ca22 : q11EdgeS003G015082F03AtanShifted.hi = N3.frac (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanShifted_exact : atanS q11EdgeS003G015082F03AtanReduced = q11EdgeS003G015082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082F03AtanReduced q11EdgeS003G015082F03AtanRatio q11EdgeS003G015082F03AtanIndex q11EdgeS003G015082F03AtanSeries q11EdgeS003G015082F03AtanShifted
    q11EdgeS003G015082F03AtanIndex_exact q11EdgeS003G015082F03AtanRatio_exact q11EdgeS003G015082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F03AtanSeries.lo = N3.frac (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c92b9650150424b
  have hBridge5 : q11EdgeS003G015082F03AtanSeries.hi = N3.frac (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57ecaf5eb2b70fda
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G015082F03AtanSeries.lo) = N3.frac (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G015082F03AtanSeries.hi) = N3.frac (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G015082F03AtanShifted.lo = N3.frac (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87cbc24ca3ef6818
  have hBridge17 : q11EdgeS003G015082F03AtanShifted.hi = N3.frac (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7b6b1465634ca22
  have hInt18 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G015082F03AtanSeries.lo) = q11EdgeS003G015082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G015082F03AtanSeries.hi) = q11EdgeS003G015082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G015082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_23e55f803912eaf0 : q11EdgeS003G015082F03AtanPositive.lo = N3.frac (4689060533333735869492431319872378742519507064364484826523381941002456294240436328998310618845032342922046527426969200490542239909652057175285946194906056712983725989113) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5773bfe8149f414c : q11EdgeS003G015082F03AtanPositive.hi = N3.frac (4689060533336534201057309147630448106218413463173269091566372435347754999269611972303222165730689464413781820200141981997410077722554631403935737280427354756203104445191) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F03AtanPositive_exact : atanP q11EdgeS003G015082F03AtanMagnitude = q11EdgeS003G015082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082F03AtanMagnitude q11EdgeS003G015082F03AtanReduced q11EdgeS003G015082F03AtanShifted q11EdgeS003G015082F03AtanPositive
    q11EdgeS003G015082F03AtanReduced_exact q11EdgeS003G015082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F03AtanMagnitude = N3.frac (29780398788651995679381) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (1 : Int) * 1394394888850000000000 < (29780398788651995679381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28386003899801995679380 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082F03AtanShifted.lo = N3.frac (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87cbc24ca3ef6818
  have hBridge24 : q11EdgeS003G015082F03AtanShifted.hi = N3.frac (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7b6b1465634ca22
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (7547562703366212352951796677082807374532362056606836338250924670552897708530585429589574047687788896869686828625395479142770087339852020675144492962382227 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4689060533333735869492431319872378742519507064364484826523381941002456294240436328998310618845032342922046527426969200490542239909652057175285946194906056712983725989113 : Int) * 100000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082F03AtanShifted.hi) = N3.frac (4689060533333735869492431319872378742519507064364484826523381941002456294240436328998310618845032342922046527426969200490542239909652057175285946194906056712983725989113) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (7547562703219499187809693466906149675806388196039168294271165240767112126425624454983914905763160615927033261628377136397476071183776338452781458110709357 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4689060533336534201057309147630448106218413463173269091566372435347754999269611972303222165730689464413781820200141981997410077722554631403935737280427354756203104445191 : Int) * 200000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082F03AtanShifted.lo) = N3.frac (4689060533336534201057309147630448106218413463173269091566372435347754999269611972303222165730689464413781820200141981997410077722554631403935737280427354756203104445191) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082F03AtanPositive.lo = N3.frac (4689060533333735869492431319872378742519507064364484826523381941002456294240436328998310618845032342922046527426969200490542239909652057175285946194906056712983725989113) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23e55f803912eaf0
  have hBridge46 : q11EdgeS003G015082F03AtanPositive.hi = N3.frac (4689060533336534201057309147630448106218413463173269091566372435347754999269611972303222165730689464413781820200141981997410077722554631403935737280427354756203104445191) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5773bfe8149f414c
  have hInt47 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (4689060533333735869492431319872378742519507064364484826523381941002456294240436328998310618845032342922046527426969200490542239909652057175285946194906056712983725989113 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4689060533333735869492431319872378742519507064364484826523381941002456294240436328998310618845032342922046527426969200490542239909652057175285946194906056712983725989113 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082F03AtanShifted.hi) = q11EdgeS003G015082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (4689060533336534201057309147630448106218413463173269091566372435347754999269611972303222165730689464413781820200141981997410077722554631403935737280427354756203104445191 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4689060533336534201057309147630448106218413463173269091566372435347754999269611972303222165730689464413781820200141981997410077722554631403935737280427354756203104445191 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082F03AtanShifted.lo) = q11EdgeS003G015082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082F03AtanValue_exact : atanI q11EdgeS003G015082F03AtanArgument = q11EdgeS003G015082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082F03AtanArgument q11EdgeS003G015082F03AtanMagnitude q11EdgeS003G015082F03AtanPositive q11EdgeS003G015082F03AtanValue
    q11EdgeS003G015082F03AtanMagnitude_exact q11EdgeS003G015082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F03AtanArgument = N3.frac (29780398788651995679381) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (0 : Int) * 1394394888850000000000 ≤ (29780398788651995679381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29780398788651995679381 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082F03AtanPositive.lo = N3.frac (4689060533333735869492431319872378742519507064364484826523381941002456294240436328998310618845032342922046527426969200490542239909652057175285946194906056712983725989113) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23e55f803912eaf0
  have hBridge10 : q11EdgeS003G015082F03AtanPositive.hi = N3.frac (4689060533336534201057309147630448106218413463173269091566372435347754999269611972303222165730689464413781820200141981997410077722554631403935737280427354756203104445191) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5773bfe8149f414c
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1675664435802 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) ≤ (4689060533333735869492431319872378742519507064364484826523381941002456294240436328998310618845032342922046527426969200490542239909652057175285946194906056712983725989113 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 261905354511070316579524036856151029530111791628211150313436564061413345197673678913173762077990344437634667276057007598780024956224107496018672482908596087190284402688 rfl
  have hInt13 : (4689060533333735869492431319872378742519507064364484826523381941002456294240436328998310618845032342922046527426969200490542239909652057175285946194906056712983725989113 : Int) * 1099511627776 < ((1675664435802 : Int)+1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2814890016680371626670178192827993681415706537782384415973348535345353040583087316277399933101387342337490756037201359926973499873282426501860924982691403912809715597311 rfl
  have hBridge14 : (rdn q11EdgeS003G015082F03AtanPositive.lo) = N3.frac (1675664435802) 1099511627776 := root129_rdn_cert (1675664435802 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1675664435804 : Int)-1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) < (4689060533336534201057309147630448106218413463173269091566372435347754999269611972303222165730689464413781820200141981997410077722554631403935737280427354756203104445191 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 261908077275410122175624606873145223892908087251908640520954044228436101012163895669605065683077745601643382676645117039099625570116984581995512033891001796497785225215 rfl
  have hInt17 : (4689060533336534201057309147630448106218413463173269091566372435347754999269611972303222165730689464413781820200141981997410077722554631403935737280427354756203104445191 : Int) * 1099511627776 ≤ (1675664435804 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2814887293916031821074077622810999487052910242158686925765831055178330284768597099520968629496299941173482040636613250486653899259389549415884085431708998203502214774784 rfl
  have hBridge18 : (rup q11EdgeS003G015082F03AtanPositive.hi) = N3.frac (1675664435804) 1099511627776 := root129_rup_cert (1675664435804 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082F03AtanValue.lo = N3.frac (837832217901) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G015082F03AtanValue.hi = N3.frac (418916108951) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675664435802 : Int) * 549755813888 = (837832217901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082F03AtanPositive.lo) = q11EdgeS003G015082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675664435804 : Int) * 274877906944 = (418916108951 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082F03AtanPositive.hi) = q11EdgeS003G015082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082F03 : EV := ⟨⟨((5434416858575 : Rat) / 1099511627776), ((5434416858583 : Rat) / 1099511627776)⟩, ⟨((1946999486997 : Rat) / 1099511627776), ((973499743499 : Rat) / 549755813888)⟩, ⟨((837832217901 : Rat) / 549755813888), ((418916108951 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G015082F03AtU_exact : edge q11EdgeS003G015082F03U q11EdgeS003G015082Y = q11EdgeS003G015082F03 := by
  refine q11Edge082_exact q11EdgeS003G015082F03U q11EdgeS003G015082Y q11EdgeS003G015082F03LogArgument q11EdgeS003G015082F03AtanArgument q11EdgeS003G015082F03LogValue q11EdgeS003G015082F03AtanValue q11EdgeS003G015082F03
    q11EdgeS003G015082F03LogArgument_exact q11EdgeS003G015082F03AtanArgument_exact q11EdgeS003G015082F03LogValue_exact q11EdgeS003G015082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F03U = N3.frac (29780398788651995679381) (5074153319198756845000) := rfl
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
  have hInt18 : (0 : Int) * 5074153319198756845000 ≤ (29780398788651995679381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29780398788651995679381 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082F03LogValue.lo = N3.frac (1946999486997) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G015082F03LogValue.hi = N3.frac (973499743499) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1946999486997 : Int) * (1099511627776 : Int) = (1946999486997 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.lo) = N3.frac (1946999486997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (973499743499 : Int) * (549755813888 : Int) = (973499743499 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.hi) = N3.frac (973499743499) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082F03AtanValue.lo = N3.frac (837832217901) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G015082F03AtanValue.hi = N3.frac (418916108951) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1946999486997 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (847487859221 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.lo) - (1 : Rat)) = N3.frac (847487859221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5579090575577218450721572126720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29780398788651995679381 : Int) * (847487859221 : Int) * (5579090575577218450721572126720000 : Int) = (25238526416142341446687945180422201 : Int) * 5074153319198756845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.lo) - (1 : Rat))) = N3.frac (25238526416142341446687945180422201) (5579090575577218450721572126720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (837832217901 : Int) * (4358664512169701914626228224 : Int) = (1825420253679709180162265625 : Int) * 1014830663839751369 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082F03AtanValue.lo) = N3.frac (1825420253679709180162265625) (4358664512169701914626228224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5579090575577218450721572126720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (429160813505939880824736317440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25238526416142341446687945180422201 : Int) * 4358664512169701914626228224 + (1825420253679709180162265625 : Int) * 5579090575577218450721572126720000) * (429160813505939880824736317440000 : Int) = (2121158795450182245945818860032477 : Int) * 5579090575577218450721572126720000 * 4358664512169701914626228224 := rfl
  have hBridge57 : ((q11EdgeS003G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F03AtanValue.lo)) = N3.frac (2121158795450182245945818860032477) (429160813505939880824736317440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((973499743499 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (423743929611 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.hi) - (1 : Rat)) = N3.frac (423743929611) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2789545287788609225360786063360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29780398788651995679381 : Int) * (423743929611 : Int) * (2789545287788609225360786063360000 : Int) = (12619263208086060922738298588050791 : Int) * 5074153319198756845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.hi) - (1 : Rat))) = N3.frac (12619263208086060922738298588050791) (2789545287788609225360786063360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2179332256084850957313114112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (418916108951 : Int) * (2179332256084850957313114112 : Int) = (912710126840943961088046875 : Int) * 1014830663839751369 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082F03AtanValue.hi) = N3.frac (912710126840943961088046875) (2179332256084850957313114112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2789545287788609225360786063360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2179332256084850957313114112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (214580406752969940412368158720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12619263208086060922738298588050791 : Int) * 2179332256084850957313114112 + (912710126840943961088046875 : Int) * 2789545287788609225360786063360000) * (214580406752969940412368158720000 : Int) = (1060579397726343784071615276003907 : Int) * 2789545287788609225360786063360000 * 2179332256084850957313114112 := rfl
  have hBridge77 : ((q11EdgeS003G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F03AtanValue.hi)) = N3.frac (1060579397726343784071615276003907) (214580406752969940412368158720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (429160813505939880824736317440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5434416858575 : Int) * 429160813505939880824736317440000 ≤ (2121158795450182245945818860032477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 368064701369453120550708447281152 rfl
  have hInt80 : (2121158795450182245945818860032477 : Int) * 1099511627776 < ((5434416858575 : Int)+1) * 429160813505939880824736317440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61096112136486760274027870158847 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F03AtanValue.lo))) = N3.frac (5434416858575) 1099511627776 := root129_rdn_cert (5434416858575 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (214580406752969940412368158720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5434416858583 : Int)-1) * 214580406752969940412368158720000 < (1060579397726343784071615276003907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59284947103674306297327970680831 rfl
  have hInt84 : (1060579397726343784071615276003907 : Int) * 1099511627776 ≤ (5434416858583 : Int) * 214580406752969940412368158720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155295459649295634115040188039168 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F03AtanValue.hi))) = N3.frac (5434416858583) 1099511627776 := root129_rup_cert (5434416858583 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082F03.g.lo = N3.frac (5434416858575) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5434416858575 : Int) * 1099511627776 = (5434416858575 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F03AtanValue.lo))) = q11EdgeS003G015082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082F03.g.hi = N3.frac (5434416858583) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5434416858583 : Int) * 1099511627776 = (5434416858583 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F03AtanValue.hi))) = q11EdgeS003G015082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082F03.l.lo = N3.frac (1946999486997) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1946999486997 : Int) * 1099511627776 = (1946999486997 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.lo) = q11EdgeS003G015082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082F03.l.hi = N3.frac (973499743499) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (973499743499 : Int) * 549755813888 = (973499743499 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F03LogValue.hi) = q11EdgeS003G015082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082F03.a.lo = N3.frac (837832217901) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (837832217901 : Int) * 549755813888 = (837832217901 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G015082F03AtanValue.lo = q11EdgeS003G015082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082F03.a.hi = N3.frac (418916108951) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (418916108951 : Int) * 274877906944 = (418916108951 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G015082F03AtanValue.hi = q11EdgeS003G015082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082F03_exact : edge (q11EdgeS003G015082X + frequencyEdge 3) q11EdgeS003G015082Y = q11EdgeS003G015082F03 := by
  rw [q11EdgeS003G015082F03U_exact]
  exact q11EdgeS003G015082F03AtU_exact

end Li2Lean.P0.Q11Data
end
