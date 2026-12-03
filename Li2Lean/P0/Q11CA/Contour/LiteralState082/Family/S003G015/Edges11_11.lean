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
def q11EdgeS003G015082F02U : Rat := ((24706245469453238834381 : Rat) / 5074153319198756845000)
def q11EdgeS003G015082F02LogArgument : Rat := ((612342902302929693612128770780369047547653161 : Rat) / 25747031906735761170500941393434354025000000)
def q11EdgeS003G015082F02AtanArgument : Rat := ((24706245469453238834381 : Rat) / 1394394888850000000000)
theorem q11EdgeS003G015082F02U_exact : q11EdgeS003G015082X + frequencyEdge 2 = q11EdgeS003G015082F02U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 2 + (5 : Int) * 5074153319198756845000) * (5074153319198756845000 : Int) = (24706245469453238834381 : Int) * 5074153319198756845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G015082X + frequencyEdge 2) = N3.frac (24706245469453238834381) (5074153319198756845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082F02U = N3.frac (24706245469453238834381) (5074153319198756845000) := rfl
  have hInt9 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24706245469453238834381 : Int) * 5074153319198756845000 = (24706245469453238834381 : Int) * 5074153319198756845000 := rfl
  have hBridge12 : (q11EdgeS003G015082X + frequencyEdge 2) = q11EdgeS003G015082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082F02LogArgument_exact : q11EdgeS003G015082F02U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082F02LogArgument := by
  have hBridge1 : q11EdgeS003G015082F02U = N3.frac (24706245469453238834381) (5074153319198756845000) := rfl
  have hInt2 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24706245469453238834381 : Int) * (24706245469453238834381 : Int) * (25747031906735761170500941393434354025000000 : Int) = (610398565196878689757806270780369047547653161 : Int) * 5074153319198756845000 * 5074153319198756845000 := rfl
  have hBridge6 : (q11EdgeS003G015082F02U * q11EdgeS003G015082F02U) = N3.frac (610398565196878689757806270780369047547653161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02U ^ 2) = (q11EdgeS003G015082F02U * q11EdgeS003G015082F02U) := pow_two q11EdgeS003G015082F02U
  have hBridge8 : (q11EdgeS003G015082F02U ^ 2) = N3.frac (610398565196878689757806270780369047547653161) (25747031906735761170500941393434354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((610398565196878689757806270780369047547653161 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 25747031906735761170500941393434354025000000) * (25747031906735761170500941393434354025000000 : Int) = (612342902302929693612128770780369047547653161 : Int) * 25747031906735761170500941393434354025000000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082F02U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (612342902302929693612128770780369047547653161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082F02LogArgument = N3.frac (612342902302929693612128770780369047547653161) (25747031906735761170500941393434354025000000) := rfl
  have hInt23 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (612342902302929693612128770780369047547653161 : Int) * 25747031906735761170500941393434354025000000 = (612342902302929693612128770780369047547653161 : Int) * 25747031906735761170500941393434354025000000 := rfl
  have hBridge26 : ((q11EdgeS003G015082F02U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082F02AtanArgument_exact : q11EdgeS003G015082F02U / q11EdgeS003G015082Y = q11EdgeS003G015082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G015082F02U = N3.frac (24706245469453238834381) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24706245469453238834381 : Int) * 1014830663839751369 * (1394394888850000000000 : Int) = (24706245469453238834381 : Int) * 5074153319198756845000 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082F02U / q11EdgeS003G015082Y) = N3.frac (24706245469453238834381) (1394394888850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082F02AtanArgument = N3.frac (24706245469453238834381) (1394394888850000000000) := rfl
  have hInt10 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24706245469453238834381 : Int) * 1394394888850000000000 = (24706245469453238834381 : Int) * 1394394888850000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082F02U / q11EdgeS003G015082Y) = q11EdgeS003G015082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082F02LogK : Int := 5
def q11EdgeS003G015082F02LogDown : Rat := ((817179315691 : Rat) / 1099511627776)
def q11EdgeS003G015082F02LogUp : Rat := ((204294828923 : Rat) / 274877906944)
def q11EdgeS003G015082F02LogY : Rat := ((-282332312085 : Rat) / 1916690943467)
theorem q11EdgeS003G015082F02LogK_exact : logRed q11EdgeS003G015082F02LogArgument = q11EdgeS003G015082F02LogK := by
  have hBridge1 : q11EdgeS003G015082F02LogArgument = N3.frac (612342902302929693612128770780369047547653161) (25747031906735761170500941393434354025000000) := rfl
  have hInt2 : (25747031906735761170500941393434354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5553370029816657022811100990092165758403559 : Int) * 612342902302929693612128770780369047547653161 + (132076067406061128333311171537996050763899216 : Int) * 25747031906735761170500941393434354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082F02LogArgument.num = (612342902302929693612128770780369047547653161 : Int) ∧ q11EdgeS003G015082F02LogArgument.den = (25747031906735761170500941393434354025000000 : Nat) := N3.canonical hInt2 (-5553370029816657022811100990092165758403559) (132076067406061128333311171537996050763899216) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 612342902302929693612128770780369047547653161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (612342902302929693612128770780369047547653161 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 612342902302929693612128770780369047547653161 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (612342902302929693612128770780369047547653161 : Int) * 1 * (411952510507772178728015062294949664400000000 : Int) = (612342902302929693612128770780369047547653161 : Int) * 25747031906735761170500941393434354025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082F02LogArgument / pow2z (4 : Int)) = N3.frac (612342902302929693612128770780369047547653161) (411952510507772178728015062294949664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (411952510507772178728015062294949664400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411952510507772178728015062294949664399999999 rfl
  have hInt41 : (4 : Int) * 411952510507772178728015062294949664400000000 < (612342902302929693612128770780369047547653161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189218664877700365924326063161308485042959482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G015082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G015082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 612342902302929693612128770780369047547653161 : Int) - (Nat.log2 25747031906735761170500941393434354025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G015082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G015082F02LogDown_exact : rdn (q11EdgeS003G015082F02LogArgument / pow2z q11EdgeS003G015082F02LogK) = q11EdgeS003G015082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G015082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G015082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F02LogArgument = N3.frac (612342902302929693612128770780369047547653161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (823905021015544357456030124589899328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612342902302929693612128770780369047547653161 : Int) * 1 * (823905021015544357456030124589899328800000000 : Int) = (612342902302929693612128770780369047547653161 : Int) * 25747031906735761170500941393434354025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F02LogArgument / pow2z q11EdgeS003G015082F02LogK) = N3.frac (612342902302929693612128770780369047547653161) (823905021015544357456030124589899328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (823905021015544357456030124589899328800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817179315691 : Int) * 823905021015544357456030124589899328800000000 ≤ (612342902302929693612128770780369047547653161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312854577381663103390151735762659778981799936 rfl
  have hInt18 : (612342902302929693612128770780369047547653161 : Int) * 1099511627776 < ((817179315691 : Int)+1) * 823905021015544357456030124589899328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511050443633881254065878388827239549818200063 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082F02LogArgument / pow2z q11EdgeS003G015082F02LogK)) = N3.frac (817179315691) 1099511627776 := root129_rdn_cert (817179315691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082F02LogDown = N3.frac (817179315691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817179315691 : Int) * 1099511627776 = (817179315691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082F02LogArgument / pow2z q11EdgeS003G015082F02LogK)) = q11EdgeS003G015082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082F02LogUp_exact : rup (q11EdgeS003G015082F02LogArgument / pow2z q11EdgeS003G015082F02LogK) = q11EdgeS003G015082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G015082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G015082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F02LogArgument = N3.frac (612342902302929693612128770780369047547653161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (823905021015544357456030124589899328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612342902302929693612128770780369047547653161 : Int) * 1 * (823905021015544357456030124589899328800000000 : Int) = (612342902302929693612128770780369047547653161 : Int) * 25747031906735761170500941393434354025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F02LogArgument / pow2z q11EdgeS003G015082F02LogK) = N3.frac (612342902302929693612128770780369047547653161) (823905021015544357456030124589899328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (823905021015544357456030124589899328800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817179315692 : Int)-1) * 823905021015544357456030124589899328800000000 < (612342902302929693612128770780369047547653161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312854577381663103390151735762659778981799935 rfl
  have hInt18 : (612342902302929693612128770780369047547653161 : Int) * 1099511627776 ≤ (817179315692 : Int) * 823905021015544357456030124589899328800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511050443633881254065878388827239549818200064 rfl
  have hBridge19 : (rup (q11EdgeS003G015082F02LogArgument / pow2z q11EdgeS003G015082F02LogK)) = N3.frac (817179315692) 1099511627776 := root129_rup_cert (817179315692 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082F02LogUp = N3.frac (204294828923) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817179315692 : Int) * 274877906944 = (204294828923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082F02LogArgument / pow2z q11EdgeS003G015082F02LogK)) = q11EdgeS003G015082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082F02LogY_exact : logCoordinate q11EdgeS003G015082F02LogDown = q11EdgeS003G015082F02LogY := by
  have hBridge1 : q11EdgeS003G015082F02LogDown = N3.frac (817179315691) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((817179315691 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-282332312085 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082F02LogDown - (1 : Rat)) = N3.frac (-282332312085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((817179315691 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916690943467 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082F02LogDown + (1 : Rat)) = N3.frac (1916690943467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-282332312085 : Int) * 1099511627776 * (1916690943467 : Int) = (-282332312085 : Int) * 1099511627776 * (1916690943467 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082F02LogDown - (1 : Rat)) / (q11EdgeS003G015082F02LogDown + (1 : Rat))) = N3.frac (-282332312085) (1916690943467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082F02LogDown = ((q11EdgeS003G015082F02LogDown - (1 : Rat)) / (q11EdgeS003G015082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082F02LogDown = N3.frac (-282332312085) (1916690943467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt23 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-282332312085 : Int) * 1916690943467 = (-282332312085 : Int) * 1916690943467 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082F02LogDown = q11EdgeS003G015082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082F02LogH0 : Rat := ((51901827892115173700344460623686740826941476408336907665903707088263703736805662873638032142811267371622724216933679242668348 : Rat) / 51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573)
def q11EdgeS003G015082F02LogH1 : Rat := ((14210615870040747073762993231638865523126642961568301331174495928109453423394137459412303369111385037 : Rat) / 42075443860092175409357491906731439617850972092364715261768750835227918546220558036799344497106337671)
def q11EdgeS003G015082F02LogH2 : Rat := ((3877897930388743002586927309862899606386444117827364023259007908201454107488 : Rat) / 19088564693540676410886281050884606821022761365799306261999691516290746313065)
def q11EdgeS003G015082F02LogH3 : Rat := ((151006983112153925029632143626926403574507109901831 : Rat) / 1039199880874238987310706363825499518388025066489917)
def q11EdgeS003G015082F02LogH4 : Rat := ((41128149710477961023206004 : Rat) / 363696713104073440408028811)
def q11EdgeS003G015082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082F02LogP1 : Rat := ((79711534447261837047225 : Rat) / 3673704172768418589980089)
def q11EdgeS003G015082F02LogP2 : Rat := ((6353928723937010461427821265158449506880200625 : Rat) / 13496102349016090744294887841889604134909416447921)
def q11EdgeS003G015082F02LogP3 : Rat := ((506481408353551456789656918577951064258325427812599198428465599515625 : Rat) / 49580687515690068599704626106193783950708471079998198083116081860495444969)
def q11EdgeS003G015082F02LogP4 : Rat := ((40372410228871806099113422860826121458789060798275959030776809765913159995199035640250390625 : Rat) / 182144778615117642464751047215287617393294251482098334466531388897090556477145272886577248905222241)
def q11EdgeS003G015082F02LogP5 : Rat := ((3218146768677701118500268482682863271871911634495469963697277983307676532135042529327911622678104059015902822265625 : Rat) / 669146033246337499349224451916053619220763935794112887073009288331056448101371085679650689850049859350274730462908309959449)
def q11EdgeS003G015082F02LogP6 : Rat := ((256523417007796943395551824514692668792284422390041071217501830754497722101735229894181502430506373935954451851304896905783950234619140625 : Rat) / 2458244574528505026437213571214508719692334172337888424932537215396427433259251597502006276591386197803252586113793831296911672801303790397307410961)
theorem q11EdgeS003G015082F02LogH6_exact : hsum (q11EdgeS003G015082F02LogY ^ 2) 6 0 = q11EdgeS003G015082F02LogH6 := by
  have hBridge1 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt2 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge6 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge8 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082F02LogH5_exact : hsum (q11EdgeS003G015082F02LogY ^ 2) 5 1 = q11EdgeS003G015082F02LogH5 := by
  have hBridge1 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt2 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge6 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge8 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79711534447261837047225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3673704172768418589980089 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH6)) = q11EdgeS003G015082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F02LogY ^ 2) 5 0 q11EdgeS003G015082F02LogH6 q11EdgeS003G015082F02LogH5 q11EdgeS003G015082F02LogH6_exact hBridge32
theorem q11EdgeS003G015082F02LogH4_exact : hsum (q11EdgeS003G015082F02LogY ^ 2) 4 2 = q11EdgeS003G015082F02LogH4 := by
  have hBridge1 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt2 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge6 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge8 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F02LogH4 = N3.frac (41128149710477961023206004) (363696713104073440408028811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40410745900452604489780979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79711534447261837047225 : Int) * (1 : Int) * (40410745900452604489780979 : Int) = (79711534447261837047225 : Int) * 3673704172768418589980089 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH5) = N3.frac (79711534447261837047225) (40410745900452604489780979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40410745900452604489780979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363696713104073440408028811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40410745900452604489780979 + (79711534447261837047225 : Int) * 9) * (363696713104073440408028811 : Int) = (41128149710477961023206004 : Int) * 9 * 40410745900452604489780979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH5)) = N3.frac (41128149710477961023206004) (363696713104073440408028811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363696713104073440408028811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363696713104073440408028811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41128149710477961023206004 : Int) * 363696713104073440408028811 = (41128149710477961023206004 : Int) * 363696713104073440408028811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH5)) = q11EdgeS003G015082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F02LogY ^ 2) 4 1 q11EdgeS003G015082F02LogH5 q11EdgeS003G015082F02LogH4 q11EdgeS003G015082F02LogH5_exact hBridge32
theorem q11EdgeS003G015082F02LogH3_exact : hsum (q11EdgeS003G015082F02LogY ^ 2) 3 3 = q11EdgeS003G015082F02LogH3 := by
  have hBridge1 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt2 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge6 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge8 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F02LogH3 = N3.frac (151006983112153925029632143626926403574507109901831) (1039199880874238987310706363825499518388025066489917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F02LogH4 = N3.frac (41128149710477961023206004) (363696713104073440408028811) := rfl
  have hInt19 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363696713104073440408028811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148457125839176998187243766260785645484003580927131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79711534447261837047225 : Int) * (41128149710477961023206004 : Int) * (148457125839176998187243766260785645484003580927131 : Int) = (364265324710989548912625338020108298643361282100 : Int) * 3673704172768418589980089 * 363696713104073440408028811 := rfl
  have hBridge23 : ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH4) = N3.frac (364265324710989548912625338020108298643361282100) (148457125839176998187243766260785645484003580927131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148457125839176998187243766260785645484003580927131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1039199880874238987310706363825499518388025066489917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148457125839176998187243766260785645484003580927131 + (364265324710989548912625338020108298643361282100 : Int) * 7) * (1039199880874238987310706363825499518388025066489917 : Int) = (151006983112153925029632143626926403574507109901831 : Int) * 7 * 148457125839176998187243766260785645484003580927131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH4)) = N3.frac (151006983112153925029632143626926403574507109901831) (1039199880874238987310706363825499518388025066489917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1039199880874238987310706363825499518388025066489917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1039199880874238987310706363825499518388025066489917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151006983112153925029632143626926403574507109901831 : Int) * 1039199880874238987310706363825499518388025066489917 = (151006983112153925029632143626926403574507109901831 : Int) * 1039199880874238987310706363825499518388025066489917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH4)) = q11EdgeS003G015082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F02LogY ^ 2) 3 2 q11EdgeS003G015082F02LogH4 q11EdgeS003G015082F02LogH3 q11EdgeS003G015082F02LogH4_exact hBridge32
theorem q11EdgeS003G015082F02LogH2_exact : hsum (q11EdgeS003G015082F02LogY ^ 2) 2 4 = q11EdgeS003G015082F02LogH2 := by
  have hBridge1 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt2 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge6 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge8 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F02LogH2 = N3.frac (3877897930388743002586927309862899606386444117827364023259007908201454107488) (19088564693540676410886281050884606821022761365799306261999691516290746313065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F02LogH3 = N3.frac (151006983112153925029632143626926403574507109901831) (1039199880874238987310706363825499518388025066489917) := rfl
  have hInt19 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1039199880874238987310706363825499518388025066489917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3817712938708135282177256210176921364204552273159861252399938303258149262613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79711534447261837047225 : Int) * (151006983112153925029632143626926403574507109901831 : Int) * (3817712938708135282177256210176921364204552273159861252399938303258149262613 : Int) = (12036998336121544081934219937195648436378368933500554171813920988660968975 : Int) * 3673704172768418589980089 * 1039199880874238987310706363825499518388025066489917 := rfl
  have hBridge23 : ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH3) = N3.frac (12036998336121544081934219937195648436378368933500554171813920988660968975) (3817712938708135282177256210176921364204552273159861252399938303258149262613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3817712938708135282177256210176921364204552273159861252399938303258149262613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19088564693540676410886281050884606821022761365799306261999691516290746313065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3817712938708135282177256210176921364204552273159861252399938303258149262613 + (12036998336121544081934219937195648436378368933500554171813920988660968975 : Int) * 5) * (19088564693540676410886281050884606821022761365799306261999691516290746313065 : Int) = (3877897930388743002586927309862899606386444117827364023259007908201454107488 : Int) * 5 * 3817712938708135282177256210176921364204552273159861252399938303258149262613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH3)) = N3.frac (3877897930388743002586927309862899606386444117827364023259007908201454107488) (19088564693540676410886281050884606821022761365799306261999691516290746313065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19088564693540676410886281050884606821022761365799306261999691516290746313065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19088564693540676410886281050884606821022761365799306261999691516290746313065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3877897930388743002586927309862899606386444117827364023259007908201454107488 : Int) * 19088564693540676410886281050884606821022761365799306261999691516290746313065 = (3877897930388743002586927309862899606386444117827364023259007908201454107488 : Int) * 19088564693540676410886281050884606821022761365799306261999691516290746313065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH3)) = q11EdgeS003G015082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F02LogY ^ 2) 2 3 q11EdgeS003G015082F02LogH3 q11EdgeS003G015082F02LogH2 q11EdgeS003G015082F02LogH3_exact hBridge32
theorem q11EdgeS003G015082F02LogH1_exact : hsum (q11EdgeS003G015082F02LogY ^ 2) 1 5 = q11EdgeS003G015082F02LogH1 := by
  have hBridge1 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt2 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge6 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge8 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F02LogH1 = N3.frac (14210615870040747073762993231638865523126642961568301331174495928109453423394137459412303369111385037) (42075443860092175409357491906731439617850972092364715261768750835227918546220558036799344497106337671) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F02LogH2 = N3.frac (3877897930388743002586927309862899606386444117827364023259007908201454107488) (19088564693540676410886281050884606821022761365799306261999691516290746313065) := rfl
  have hInt19 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19088564693540676410886281050884606821022761365799306261999691516290746313065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14025147953364058469785830635577146539283657364121571753922916945075972848740186012266448165702112557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79711534447261837047225 : Int) * (3877897930388743002586927309862899606386444117827364023259007908201454107488 : Int) * (14025147953364058469785830635577146539283657364121571753922916945075972848740186012266448165702112557 : Int) = (61822638892229534659054198687239661280995199148909859083859661011160191551317149048618401136424160 : Int) * 3673704172768418589980089 * 19088564693540676410886281050884606821022761365799306261999691516290746313065 := rfl
  have hBridge23 : ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH2) = N3.frac (61822638892229534659054198687239661280995199148909859083859661011160191551317149048618401136424160) (14025147953364058469785830635577146539283657364121571753922916945075972848740186012266448165702112557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14025147953364058469785830635577146539283657364121571753922916945075972848740186012266448165702112557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42075443860092175409357491906731439617850972092364715261768750835227918546220558036799344497106337671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14025147953364058469785830635577146539283657364121571753922916945075972848740186012266448165702112557 + (61822638892229534659054198687239661280995199148909859083859661011160191551317149048618401136424160 : Int) * 3) * (42075443860092175409357491906731439617850972092364715261768750835227918546220558036799344497106337671 : Int) = (14210615870040747073762993231638865523126642961568301331174495928109453423394137459412303369111385037 : Int) * 3 * 14025147953364058469785830635577146539283657364121571753922916945075972848740186012266448165702112557 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH2)) = N3.frac (14210615870040747073762993231638865523126642961568301331174495928109453423394137459412303369111385037) (42075443860092175409357491906731439617850972092364715261768750835227918546220558036799344497106337671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42075443860092175409357491906731439617850972092364715261768750835227918546220558036799344497106337671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42075443860092175409357491906731439617850972092364715261768750835227918546220558036799344497106337671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14210615870040747073762993231638865523126642961568301331174495928109453423394137459412303369111385037 : Int) * 42075443860092175409357491906731439617850972092364715261768750835227918546220558036799344497106337671 = (14210615870040747073762993231638865523126642961568301331174495928109453423394137459412303369111385037 : Int) * 42075443860092175409357491906731439617850972092364715261768750835227918546220558036799344497106337671 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH2)) = q11EdgeS003G015082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F02LogY ^ 2) 1 4 q11EdgeS003G015082F02LogH2 q11EdgeS003G015082F02LogH1 q11EdgeS003G015082F02LogH2_exact hBridge32
theorem q11EdgeS003G015082F02LogH0_exact : hsum (q11EdgeS003G015082F02LogY ^ 2) 0 6 = q11EdgeS003G015082F02LogH0 := by
  have hBridge1 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt2 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge6 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge8 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F02LogH0 = N3.frac (51901827892115173700344460623686740826941476408336907665903707088263703736805662873638032142811267371622724216933679242668348) (51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F02LogH1 = N3.frac (14210615870040747073762993231638865523126642961568301331174495928109453423394137459412303369111385037) (42075443860092175409357491906731439617850972092364715261768750835227918546220558036799344497106337671) := rfl
  have hInt19 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42075443860092175409357491906731439617850972092364715261768750835227918546220558036799344497106337671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79711534447261837047225 : Int) * (14210615870040747073762993231638865523126642961568301331174495928109453423394137459412303369111385037 : Int) * (51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 : Int) = (377583332147186250454177826150612146942653352190215361281991886772357233000089276304929024357428201651569971289739375790775 : Int) * 3673704172768418589980089 * 42075443860092175409357491906731439617850972092364715261768750835227918546220558036799344497106337671 := rfl
  have hBridge23 : ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH1) = N3.frac (377583332147186250454177826150612146942653352190215361281991886772357233000089276304929024357428201651569971289739375790775) (51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 + (377583332147186250454177826150612146942653352190215361281991886772357233000089276304929024357428201651569971289739375790775 : Int) * 1) * (51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 : Int) = (51901827892115173700344460623686740826941476408336907665903707088263703736805662873638032142811267371622724216933679242668348 : Int) * 1 * 51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH1)) = N3.frac (51901827892115173700344460623686740826941476408336907665903707088263703736805662873638032142811267371622724216933679242668348) (51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51901827892115173700344460623686740826941476408336907665903707088263703736805662873638032142811267371622724216933679242668348 : Int) * 51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 = (51901827892115173700344460623686740826941476408336907665903707088263703736805662873638032142811267371622724216933679242668348 : Int) * 51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082F02LogY ^ 2) * q11EdgeS003G015082F02LogH1)) = q11EdgeS003G015082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F02LogY ^ 2) 0 5 q11EdgeS003G015082F02LogH1 q11EdgeS003G015082F02LogH0 q11EdgeS003G015082F02LogH1_exact hBridge32
theorem q11EdgeS003G015082F02LogP0_exact : (q11EdgeS003G015082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082F02LogP0 := by
  have hBridge1 : q11EdgeS003G015082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082F02LogP1_exact : (q11EdgeS003G015082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082F02LogP1 := by
  have hBridge1 : q11EdgeS003G015082F02LogP1 = N3.frac (79711534447261837047225) (3673704172768418589980089) := rfl
  have hBridge2 : q11EdgeS003G015082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt4 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge8 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge10 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79711534447261837047225 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1 * 3673704172768418589980089 := rfl
  have hBridge15 : (q11EdgeS003G015082F02LogP0 * (q11EdgeS003G015082F02LogY ^ 2)) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79711534447261837047225 : Int) * 3673704172768418589980089 = (79711534447261837047225 : Int) * 3673704172768418589980089 := rfl
  have hBridge19 : (q11EdgeS003G015082F02LogP0 * (q11EdgeS003G015082F02LogY ^ 2)) = q11EdgeS003G015082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F02LogY ^ 2) 0 q11EdgeS003G015082F02LogP0 q11EdgeS003G015082F02LogP1 q11EdgeS003G015082F02LogP0_exact hBridge19
theorem q11EdgeS003G015082F02LogP2_exact : (q11EdgeS003G015082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082F02LogP2 := by
  have hBridge1 : q11EdgeS003G015082F02LogP2 = N3.frac (6353928723937010461427821265158449506880200625) (13496102349016090744294887841889604134909416447921) := rfl
  have hBridge2 : q11EdgeS003G015082F02LogP1 = N3.frac (79711534447261837047225) (3673704172768418589980089) := rfl
  have hBridge3 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt4 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge8 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge10 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge9.trans hBridge8
  have hInt11 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13496102349016090744294887841889604134909416447921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79711534447261837047225 : Int) * (79711534447261837047225 : Int) * (13496102349016090744294887841889604134909416447921 : Int) = (6353928723937010461427821265158449506880200625 : Int) * 3673704172768418589980089 * 3673704172768418589980089 := rfl
  have hBridge15 : (q11EdgeS003G015082F02LogP1 * (q11EdgeS003G015082F02LogY ^ 2)) = N3.frac (6353928723937010461427821265158449506880200625) (13496102349016090744294887841889604134909416447921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13496102349016090744294887841889604134909416447921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13496102349016090744294887841889604134909416447921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6353928723937010461427821265158449506880200625 : Int) * 13496102349016090744294887841889604134909416447921 = (6353928723937010461427821265158449506880200625 : Int) * 13496102349016090744294887841889604134909416447921 := rfl
  have hBridge19 : (q11EdgeS003G015082F02LogP1 * (q11EdgeS003G015082F02LogY ^ 2)) = q11EdgeS003G015082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F02LogY ^ 2) 1 q11EdgeS003G015082F02LogP1 q11EdgeS003G015082F02LogP2 q11EdgeS003G015082F02LogP1_exact hBridge19
theorem q11EdgeS003G015082F02LogP3_exact : (q11EdgeS003G015082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082F02LogP3 := by
  have hBridge1 : q11EdgeS003G015082F02LogP3 = N3.frac (506481408353551456789656918577951064258325427812599198428465599515625) (49580687515690068599704626106193783950708471079998198083116081860495444969) := rfl
  have hBridge2 : q11EdgeS003G015082F02LogP2 = N3.frac (6353928723937010461427821265158449506880200625) (13496102349016090744294887841889604134909416447921) := rfl
  have hBridge3 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt4 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge8 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge10 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge9.trans hBridge8
  have hInt11 : (13496102349016090744294887841889604134909416447921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49580687515690068599704626106193783950708471079998198083116081860495444969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6353928723937010461427821265158449506880200625 : Int) * (79711534447261837047225 : Int) * (49580687515690068599704626106193783950708471079998198083116081860495444969 : Int) = (506481408353551456789656918577951064258325427812599198428465599515625 : Int) * 13496102349016090744294887841889604134909416447921 * 3673704172768418589980089 := rfl
  have hBridge15 : (q11EdgeS003G015082F02LogP2 * (q11EdgeS003G015082F02LogY ^ 2)) = N3.frac (506481408353551456789656918577951064258325427812599198428465599515625) (49580687515690068599704626106193783950708471079998198083116081860495444969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49580687515690068599704626106193783950708471079998198083116081860495444969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49580687515690068599704626106193783950708471079998198083116081860495444969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (506481408353551456789656918577951064258325427812599198428465599515625 : Int) * 49580687515690068599704626106193783950708471079998198083116081860495444969 = (506481408353551456789656918577951064258325427812599198428465599515625 : Int) * 49580687515690068599704626106193783950708471079998198083116081860495444969 := rfl
  have hBridge19 : (q11EdgeS003G015082F02LogP2 * (q11EdgeS003G015082F02LogY ^ 2)) = q11EdgeS003G015082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F02LogY ^ 2) 2 q11EdgeS003G015082F02LogP2 q11EdgeS003G015082F02LogP3 q11EdgeS003G015082F02LogP2_exact hBridge19
theorem q11EdgeS003G015082F02LogP4_exact : (q11EdgeS003G015082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082F02LogP4 := by
  have hBridge1 : q11EdgeS003G015082F02LogP4 = N3.frac (40372410228871806099113422860826121458789060798275959030776809765913159995199035640250390625) (182144778615117642464751047215287617393294251482098334466531388897090556477145272886577248905222241) := rfl
  have hBridge2 : q11EdgeS003G015082F02LogP3 = N3.frac (506481408353551456789656918577951064258325427812599198428465599515625) (49580687515690068599704626106193783950708471079998198083116081860495444969) := rfl
  have hBridge3 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt4 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge8 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge10 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge9.trans hBridge8
  have hInt11 : (49580687515690068599704626106193783950708471079998198083116081860495444969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182144778615117642464751047215287617393294251482098334466531388897090556477145272886577248905222241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (506481408353551456789656918577951064258325427812599198428465599515625 : Int) * (79711534447261837047225 : Int) * (182144778615117642464751047215287617393294251482098334466531388897090556477145272886577248905222241 : Int) = (40372410228871806099113422860826121458789060798275959030776809765913159995199035640250390625 : Int) * 49580687515690068599704626106193783950708471079998198083116081860495444969 * 3673704172768418589980089 := rfl
  have hBridge15 : (q11EdgeS003G015082F02LogP3 * (q11EdgeS003G015082F02LogY ^ 2)) = N3.frac (40372410228871806099113422860826121458789060798275959030776809765913159995199035640250390625) (182144778615117642464751047215287617393294251482098334466531388897090556477145272886577248905222241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182144778615117642464751047215287617393294251482098334466531388897090556477145272886577248905222241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182144778615117642464751047215287617393294251482098334466531388897090556477145272886577248905222241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40372410228871806099113422860826121458789060798275959030776809765913159995199035640250390625 : Int) * 182144778615117642464751047215287617393294251482098334466531388897090556477145272886577248905222241 = (40372410228871806099113422860826121458789060798275959030776809765913159995199035640250390625 : Int) * 182144778615117642464751047215287617393294251482098334466531388897090556477145272886577248905222241 := rfl
  have hBridge19 : (q11EdgeS003G015082F02LogP3 * (q11EdgeS003G015082F02LogY ^ 2)) = q11EdgeS003G015082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F02LogY ^ 2) 3 q11EdgeS003G015082F02LogP3 q11EdgeS003G015082F02LogP4 q11EdgeS003G015082F02LogP3_exact hBridge19
theorem q11EdgeS003G015082F02LogP5_exact : (q11EdgeS003G015082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082F02LogP5 := by
  have hBridge1 : q11EdgeS003G015082F02LogP5 = N3.frac (3218146768677701118500268482682863271871911634495469963697277983307676532135042529327911622678104059015902822265625) (669146033246337499349224451916053619220763935794112887073009288331056448101371085679650689850049859350274730462908309959449) := rfl
  have hBridge2 : q11EdgeS003G015082F02LogP4 = N3.frac (40372410228871806099113422860826121458789060798275959030776809765913159995199035640250390625) (182144778615117642464751047215287617393294251482098334466531388897090556477145272886577248905222241) := rfl
  have hBridge3 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt4 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge8 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge10 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge9.trans hBridge8
  have hInt11 : (182144778615117642464751047215287617393294251482098334466531388897090556477145272886577248905222241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (669146033246337499349224451916053619220763935794112887073009288331056448101371085679650689850049859350274730462908309959449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40372410228871806099113422860826121458789060798275959030776809765913159995199035640250390625 : Int) * (79711534447261837047225 : Int) * (669146033246337499349224451916053619220763935794112887073009288331056448101371085679650689850049859350274730462908309959449 : Int) = (3218146768677701118500268482682863271871911634495469963697277983307676532135042529327911622678104059015902822265625 : Int) * 182144778615117642464751047215287617393294251482098334466531388897090556477145272886577248905222241 * 3673704172768418589980089 := rfl
  have hBridge15 : (q11EdgeS003G015082F02LogP4 * (q11EdgeS003G015082F02LogY ^ 2)) = N3.frac (3218146768677701118500268482682863271871911634495469963697277983307676532135042529327911622678104059015902822265625) (669146033246337499349224451916053619220763935794112887073009288331056448101371085679650689850049859350274730462908309959449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669146033246337499349224451916053619220763935794112887073009288331056448101371085679650689850049859350274730462908309959449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (669146033246337499349224451916053619220763935794112887073009288331056448101371085679650689850049859350274730462908309959449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3218146768677701118500268482682863271871911634495469963697277983307676532135042529327911622678104059015902822265625 : Int) * 669146033246337499349224451916053619220763935794112887073009288331056448101371085679650689850049859350274730462908309959449 = (3218146768677701118500268482682863271871911634495469963697277983307676532135042529327911622678104059015902822265625 : Int) * 669146033246337499349224451916053619220763935794112887073009288331056448101371085679650689850049859350274730462908309959449 := rfl
  have hBridge19 : (q11EdgeS003G015082F02LogP4 * (q11EdgeS003G015082F02LogY ^ 2)) = q11EdgeS003G015082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F02LogY ^ 2) 4 q11EdgeS003G015082F02LogP4 q11EdgeS003G015082F02LogP5 q11EdgeS003G015082F02LogP4_exact hBridge19
theorem q11EdgeS003G015082F02LogP6_exact : (q11EdgeS003G015082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082F02LogP6 := by
  have hBridge1 : q11EdgeS003G015082F02LogP6 = N3.frac (256523417007796943395551824514692668792284422390041071217501830754497722101735229894181502430506373935954451851304896905783950234619140625) (2458244574528505026437213571214508719692334172337888424932537215396427433259251597502006276591386197803252586113793831296911672801303790397307410961) := rfl
  have hBridge2 : q11EdgeS003G015082F02LogP5 = N3.frac (3218146768677701118500268482682863271871911634495469963697277983307676532135042529327911622678104059015902822265625) (669146033246337499349224451916053619220763935794112887073009288331056448101371085679650689850049859350274730462908309959449) := rfl
  have hBridge3 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hInt4 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge8 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge10 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge9.trans hBridge8
  have hInt11 : (669146033246337499349224451916053619220763935794112887073009288331056448101371085679650689850049859350274730462908309959449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2458244574528505026437213571214508719692334172337888424932537215396427433259251597502006276591386197803252586113793831296911672801303790397307410961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3218146768677701118500268482682863271871911634495469963697277983307676532135042529327911622678104059015902822265625 : Int) * (79711534447261837047225 : Int) * (2458244574528505026437213571214508719692334172337888424932537215396427433259251597502006276591386197803252586113793831296911672801303790397307410961 : Int) = (256523417007796943395551824514692668792284422390041071217501830754497722101735229894181502430506373935954451851304896905783950234619140625 : Int) * 669146033246337499349224451916053619220763935794112887073009288331056448101371085679650689850049859350274730462908309959449 * 3673704172768418589980089 := rfl
  have hBridge15 : (q11EdgeS003G015082F02LogP5 * (q11EdgeS003G015082F02LogY ^ 2)) = N3.frac (256523417007796943395551824514692668792284422390041071217501830754497722101735229894181502430506373935954451851304896905783950234619140625) (2458244574528505026437213571214508719692334172337888424932537215396427433259251597502006276591386197803252586113793831296911672801303790397307410961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2458244574528505026437213571214508719692334172337888424932537215396427433259251597502006276591386197803252586113793831296911672801303790397307410961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2458244574528505026437213571214508719692334172337888424932537215396427433259251597502006276591386197803252586113793831296911672801303790397307410961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (256523417007796943395551824514692668792284422390041071217501830754497722101735229894181502430506373935954451851304896905783950234619140625 : Int) * 2458244574528505026437213571214508719692334172337888424932537215396427433259251597502006276591386197803252586113793831296911672801303790397307410961 = (256523417007796943395551824514692668792284422390041071217501830754497722101735229894181502430506373935954451851304896905783950234619140625 : Int) * 2458244574528505026437213571214508719692334172337888424932537215396427433259251597502006276591386197803252586113793831296911672801303790397307410961 := rfl
  have hBridge19 : (q11EdgeS003G015082F02LogP5 * (q11EdgeS003G015082F02LogY ^ 2)) = q11EdgeS003G015082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F02LogY ^ 2) 5 q11EdgeS003G015082F02LogP5 q11EdgeS003G015082F02LogP6 q11EdgeS003G015082F02LogP5_exact hBridge19
def q11EdgeS003G015082F02LogPositive : QI := ⟨((871080684299 : Rat) / 274877906944), ((3484322737267 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082F02LogPositive_exact : logPos q11EdgeS003G015082F02LogArgument q11EdgeS003G015082F02LogK = q11EdgeS003G015082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082F02LogArgument q11EdgeS003G015082F02LogK q11EdgeS003G015082F02LogDown q11EdgeS003G015082F02LogUp q11EdgeS003G015082F02LogY q11EdgeS003G015082F02LogH0 q11EdgeS003G015082F02LogP6 q11EdgeS003G015082F02LogPositive
    q11EdgeS003G015082F02LogDown_exact q11EdgeS003G015082F02LogUp_exact q11EdgeS003G015082F02LogY_exact q11EdgeS003G015082F02LogH0_exact q11EdgeS003G015082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F02LogDown = N3.frac (817179315691) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082F02LogUp = N3.frac (204294828923) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G015082F02LogY = N3.frac (-282332312085) (1916690943467) := rfl
  have hBridge7 : q11EdgeS003G015082F02LogH0 = N3.frac (51901827892115173700344460623686740826941476408336907665903707088263703736805662873638032142811267371622724216933679242668348) (51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573) := rfl
  have hBridge8 : q11EdgeS003G015082F02LogP6 = N3.frac (256523417007796943395551824514692668792284422390041071217501830754497722101735229894181502430506373935954451851304896905783950234619140625) (2458244574528505026437213571214508719692334172337888424932537215396427433259251597502006276591386197803252586113793831296911672801303790397307410961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (817179315691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817179315690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916690943467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916690943466 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-282332312085 : Int) * 1 < (0 : Int) * 1916690943467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282332312084 rfl
  have hBridge16 : q11EdgeS003G015082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G015082F02LogY) = N3.frac (282332312085) (1916690943467) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-282332312085) (1916690943467))
  have hInt18 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-282332312085 : Int) * (51901827892115173700344460623686740826941476408336907665903707088263703736805662873638032142811267371622724216933679242668348 : Int) * (98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591 : Int) = (-14653563070218618931929636528807718654428551893349240710953754343202094644197797111435270810269452028819364646493206769688326475687385580 : Int) * 1916690943467 * 51524244559967987449890282797536128679998823056146692304621715201491346503805573597333103118453839169971154245643939866877573 := rfl
  have hBridge22 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogH0) = N3.frac (-14653563070218618931929636528807718654428551893349240710953754343202094644197797111435270810269452028819364646493206769688326475687385580) (98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14653563070218618931929636528807718654428551893349240710953754343202094644197797111435270810269452028819364646493206769688326475687385580 : Int) * (98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591 : Int) = (-29307126140437237863859273057615437308857103786698481421907508686404189288395594222870541620538904057638729292986413539376652951374771160 : Int) * 1 * 98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogH0)) = N3.frac (-29307126140437237863859273057615437308857103786698481421907508686404189288395594222870541620538904057638729292986413539376652951374771160) (98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2458244574528505026437213571214508719692334172337888424932537215396427433259251597502006276591386197803252586113793831296911672801303790397307410961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4711695112825674295806994657449713110985998226745751938294523361204267495474876119222447350705299768312878082119755161531202266344896164844298356291270187141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282332312085 : Int) * (256523417007796943395551824514692668792284422390041071217501830754497722101735229894181502430506373935954451851304896905783950234619140625 : Int) * (4711695112825674295806994657449713110985998226745751938294523361204267495474876119222447350705299768312878082119755161531202266344896164844298356291270187141787 : Int) = (72424849427755923501062017319673364233324785582309037314947437794637701893848713046523273469843911590667602102427720167692545079224600182052001953125 : Int) * 1916690943467 * 2458244574528505026437213571214508719692334172337888424932537215396427433259251597502006276591386197803252586113793831296911672801303790397307410961 := rfl
  have hBridge32 : ((-q11EdgeS003G015082F02LogY) * q11EdgeS003G015082F02LogP6) = N3.frac (72424849427755923501062017319673364233324785582309037314947437794637701893848713046523273469843911590667602102427720167692545079224600182052001953125) (4711695112825674295806994657449713110985998226745751938294523361204267495474876119222447350705299768312878082119755161531202266344896164844298356291270187141787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1916690943467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-282332312085 : Int) * (-282332312085 : Int) * (3673704172768418589980089 : Int) = (79711534447261837047225 : Int) * 1916690943467 * 1916690943467 := rfl
  have hBridge37 : (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) = N3.frac (79711534447261837047225) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G015082F02LogY ^ 2) = (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogY) := pow_two q11EdgeS003G015082F02LogY
  have hBridge39 : (q11EdgeS003G015082F02LogY ^ 2) = N3.frac (79711534447261837047225) (3673704172768418589980089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3673704172768418589980089 - (79711534447261837047225 : Int) * 1) * (3673704172768418589980089 : Int) = (3593992638321156752932864 : Int) * 1 * 3673704172768418589980089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G015082F02LogY ^ 2)) = N3.frac (3593992638321156752932864) (3673704172768418589980089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4711695112825674295806994657449713110985998226745751938294523361204267495474876119222447350705299768312878082119755161531202266344896164844298356291270187141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3673704172768418589980089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4609461391864965243711075775582025915384181817216058751630866907173415395972426745413820926212564405123423591731902012859647583740946130713318534421101110362112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3593992638321156752932864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (72424849427755923501062017319673364233324785582309037314947437794637701893848713046523273469843911590667602102427720167692545079224600182052001953125 : Int) * 3673704172768418589980089 * (4609461391864965243711075775582025915384181817216058751630866907173415395972426745413820926212564405123423591731902012859647583740946130713318534421101110362112 : Int) = (72424849427755923501062017319673364233324785582309037314947437794637701893848713046523273469843911590667602102427720167692545079224600182052001953125 : Int) * 4711695112825674295806994657449713110985998226745751938294523361204267495474876119222447350705299768312878082119755161531202266344896164844298356291270187141787 * (3593992638321156752932864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G015082F02LogY) * q11EdgeS003G015082F02LogP6) / ((1 : Rat) - (q11EdgeS003G015082F02LogY ^ 2))) = N3.frac (72424849427755923501062017319673364233324785582309037314947437794637701893848713046523273469843911590667602102427720167692545079224600182052001953125) (4609461391864965243711075775582025915384181817216058751630866907173415395972426745413820926212564405123423591731902012859647583740946130713318534421101110362112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4609461391864965243711075775582025915384181817216058751630866907173415395972426745413820926212564405123423591731902012859647583740946130713318534421101110362112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2304730695932482621855537887791012957692090908608029375815433453586707697986213372706910463106282202561711795865951006429823791870473065356659267210550555181056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (72424849427755923501062017319673364233324785582309037314947437794637701893848713046523273469843911590667602102427720167692545079224600182052001953125 : Int) * (2304730695932482621855537887791012957692090908608029375815433453586707697986213372706910463106282202561711795865951006429823791870473065356659267210550555181056 : Int) = (72424849427755923501062017319673364233324785582309037314947437794637701893848713046523273469843911590667602102427720167692545079224600182052001953125 : Int) * 1 * 4609461391864965243711075775582025915384181817216058751630866907173415395972426745413820926212564405123423591731902012859647583740946130713318534421101110362112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G015082F02LogY) * q11EdgeS003G015082F02LogP6) / ((1 : Rat) - (q11EdgeS003G015082F02LogY ^ 2)))) = N3.frac (72424849427755923501062017319673364233324785582309037314947437794637701893848713046523273469843911590667602102427720167692545079224600182052001953125) (2304730695932482621855537887791012957692090908608029375815433453586707697986213372706910463106282202561711795865951006429823791870473065356659267210550555181056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G015082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G015082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G015082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G015082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204294828923 : Int) * 1099511627776 - (817179315691 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G015082F02LogUp - q11EdgeS003G015082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817179315691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (817179315691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (817179315691 : Int) = (1 : Int) * 1099511627776 * (817179315691 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G015082F02LogUp - q11EdgeS003G015082F02LogDown) / q11EdgeS003G015082F02LogDown) = N3.frac (1) (817179315691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2304730695932482621855537887791012957692090908608029375815433453586707697986213372706910463106282202561711795865951006429823791870473065356659267210550555181056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29307126140437237863859273057615437308857103786698481421907508686404189288395594222870541620538904057638729292986413539376652951374771160 : Int) * 2304730695932482621855537887791012957692090908608029375815433453586707697986213372706910463106282202561711795865951006429823791870473065356659267210550555181056 - (72424849427755923501062017319673364233324785582309037314947437794637701893848713046523273469843911590667602102427720167692545079224600182052001953125 : Int) * 98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591) * (177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312 : Int) = (-52664797805117197632348083974173243986654380454059908564871804123013230861265056367286418794255464881277439491362102651142475618877029558333552963678077572091745 : Int) * 98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591 * 2304730695932482621855537887791012957692090908608029375815433453586707697986213372706910463106282202561711795865951006429823791870473065356659267210550555181056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082F02LogY) * q11EdgeS003G015082F02LogP6) / ((1 : Rat) - (q11EdgeS003G015082F02LogY ^ 2))))) = N3.frac (-52664797805117197632348083974173243986654380454059908564871804123013230861265056367286418794255464881277439491362102651142475618877029558333552963678077572091745) (177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G015082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16924311026268116176879541145315933012227153774530245012072408287637376093381731958239756170194981536603146389167616605291026303675310710188175542374839091200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52664797805117197632348083974173243986654380454059908564871804123013230861265056367286418794255464881277439491362102651142475618877029558333552963678077572091745 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312) * (16924311026268116176879541145315933012227153774530245012072408287637376093381731958239756170194981536603146389167616605291026303675310710188175542374839091200000000000000000000 : Int) = (53632685849339844244928877360558970799327188167217098618669316559552928981228032458045761765659722184686951150445324471732682568481794829446011384254264000518793968009486268527 : Int) * 177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082F02LogY) * q11EdgeS003G015082F02LogP6) / ((1 : Rat) - (q11EdgeS003G015082F02LogY ^ 2))))) + ((q11EdgeS003G015082F02LogK : Rat) * L2.lo)) = N3.frac (53632685849339844244928877360558970799327188167217098618669316559552928981228032458045761765659722184686951150445324471732682568481794829446011384254264000518793968009486268527) (16924311026268116176879541145315933012227153774530245012072408287637376093381731958239756170194981536603146389167616605291026303675310710188175542374839091200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2304730695932482621855537887791012957692090908608029375815433453586707697986213372706910463106282202561711795865951006429823791870473065356659267210550555181056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29307126140437237863859273057615437308857103786698481421907508686404189288395594222870541620538904057638729292986413539376652951374771160 : Int) * 2304730695932482621855537887791012957692090908608029375815433453586707697986213372706910463106282202561711795865951006429823791870473065356659267210550555181056 + (72424849427755923501062017319673364233324785582309037314947437794637701893848713046523273469843911590667602102427720167692545079224600182052001953125 : Int) * 98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591) * (177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312 : Int) = (-52664797793963770820473671755009693319424682362127891585196212376511325440890850275633716985090880766921477106399291927368606713052377616132964535642069271310495 : Int) * 98756052917069484124647421520844962622685661495935395986896743874082224935815316764205490571180088856980291806258265778396589776753165591 * 2304730695932482621855537887791012957692090908608029375815433453586707697986213372706910463106282202561711795865951006429823791870473065356659267210550555181056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F02LogY) * q11EdgeS003G015082F02LogP6) / ((1 : Rat) - (q11EdgeS003G015082F02LogY ^ 2))))) = N3.frac (-52664797793963770820473671755009693319424682362127891585196212376511325440890850275633716985090880766921477106399291927368606713052377616132964535642069271310495) (177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817179315691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52664797793963770820473671755009693319424682362127891585196212376511325440890850275633716985090880766921477106399291927368606713052377616132964535642069271310495 : Int) * 817179315691 + (1 : Int) * 177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312) * (177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312 : Int) = (-52664797793746603963482512031758517965587751445391493605643869867612749487243197668599224832976631486702927427414534487560905710992658275891514148555826705199263 : Int) * 177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312 * 817179315691 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F02LogY) * q11EdgeS003G015082F02LogP6) / ((1 : Rat) - (q11EdgeS003G015082F02LogY ^ 2))))) + ((q11EdgeS003G015082F02LogUp - q11EdgeS003G015082F02LogDown) / q11EdgeS003G015082F02LogDown)) = N3.frac (-52664797793746603963482512031758517965587751445391493605643869867612749487243197668599224832976631486702927427414534487560905710992658275891514148555826705199263) (177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G015082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16924311026268116176879541145315933012227153774530245012072408287637376093381731958239756170194981536603146389167616605291026303675310710188175542374839091200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52664797793746603963482512031758517965587751445391493605643869867612749487243197668599224832976631486702927427414534487560905710992658275891514148555826705199263 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312) * (16924311026268116176879541145315933012227153774530245012072408287637376093381731958239756170194981536603146389167616605291026303675310710188175542374839091200000000000000000000 : Int) = (53632685850424228559442359765301090763018996018576270957912193495055417373458142681655502635658990291439983128312783464840271236283915268967564516787564686120485768878098745233 : Int) * 177464263586801161882876417359907997742290999962818261937788375926176492744938429698432105659183729597251808281678227495096431974026426032462763575212392748941312 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F02LogY) * q11EdgeS003G015082F02LogP6) / ((1 : Rat) - (q11EdgeS003G015082F02LogY ^ 2))))) + ((q11EdgeS003G015082F02LogUp - q11EdgeS003G015082F02LogDown) / q11EdgeS003G015082F02LogDown)) + ((q11EdgeS003G015082F02LogK : Rat) * L2.hi)) = N3.frac (53632685850424228559442359765301090763018996018576270957912193495055417373458142681655502635658990291439983128312783464840271236283915268967564516787564686120485768878098745233) (16924311026268116176879541145315933012227153774530245012072408287637376093381731958239756170194981536603146389167616605291026303675310710188175542374839091200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16924311026268116176879541145315933012227153774530245012072408287637376093381731958239756170194981536603146389167616605291026303675310710188175542374839091200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3484322737196 : Int) * 16924311026268116176879541145315933012227153774530245012072408287637376093381731958239756170194981536603146389167616605291026303675310710188175542374839091200000000000000000000 ≤ (53632685849339844244928877360558970799327188167217098618669316559552928981228032458045761765659722184686951150445324471732682568481794829446011384254264000518793968009486268527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3526826348605886636751937453594731562291852640361644131135429411429718550521561897016897165331469722340843012158803412525897377605783371191598589211787971280317717642007805952 rfl
  have hInt115 : (53632685849339844244928877360558970799327188167217098618669316559552928981228032458045761765659722184686951150445324471732682568481794829446011384254264000518793968009486268527 : Int) * 1099511627776 < ((3484322737196 : Int)+1) * 16924311026268116176879541145315933012227153774530245012072408287637376093381731958239756170194981536603146389167616605291026303675310710188175542374839091200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13397484677662229540127603691721201449935301134168600880936978876207657542860170061222859004863511814262303377008813192765128926069527338996576953163051119919682282357992194047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082F02LogY) * q11EdgeS003G015082F02LogP6) / ((1 : Rat) - (q11EdgeS003G015082F02LogY ^ 2))))) + ((q11EdgeS003G015082F02LogK : Rat) * L2.lo))) = N3.frac (3484322737196) 1099511627776 := root129_rdn_cert (3484322737196 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16924311026268116176879541145315933012227153774530245012072408287637376093381731958239756170194981536603146389167616605291026303675310710188175542374839091200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3484322737267 : Int)-1) * 16924311026268116176879541145315933012227153774530245012072408287637376093381731958239756170194981536603146389167616605291026303675310710188175542374839091200000000000000000000 < (53632685850424228559442359765301090763018996018576270957912193495055417373458142681655502635658990291439983128312783464840271236283915268967564516787564686120485768878098745233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11118217295318734591527240069325089750531721172293796053654425916287034734845855362683645236350690168551238463080421875514820843077481045380609974946009539801272687198950391807 rfl
  have hInt119 : (53632685850424228559442359765301090763018996018576270957912193495055417373458142681655502635658990291439983128312783464840271236283915268967564516787564686120485768878098745233 : Int) * 1099511627776 ≤ (3484322737267 : Int) * 16924311026268116176879541145315933012227153774530245012072408287637376093381731958239756170194981536603146389167616605291026303675310710188175542374839091200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5806093730949381585352301075990843261695432602236448958417982371350341358535876595556110933844291368051907926087194729776205460597829664807565567428829551398727312801049608192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F02LogY) * q11EdgeS003G015082F02LogP6) / ((1 : Rat) - (q11EdgeS003G015082F02LogY ^ 2))))) + ((q11EdgeS003G015082F02LogUp - q11EdgeS003G015082F02LogDown) / q11EdgeS003G015082F02LogDown)) + ((q11EdgeS003G015082F02LogK : Rat) * L2.hi))) = N3.frac (3484322737267) 1099511627776 := root129_rup_cert (3484322737267 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G015082F02LogPositive.lo = N3.frac (871080684299) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G015082F02LogPositive.hi = N3.frac (3484322737267) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3484322737196 : Int) * 274877906944 = (871080684299 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082F02LogY) * q11EdgeS003G015082F02LogP6) / ((1 : Rat) - (q11EdgeS003G015082F02LogY ^ 2))))) + ((q11EdgeS003G015082F02LogK : Rat) * L2.lo))) = q11EdgeS003G015082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3484322737267 : Int) * 1099511627776 = (3484322737267 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G015082F02LogY * q11EdgeS003G015082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082F02LogY) * q11EdgeS003G015082F02LogP6) / ((1 : Rat) - (q11EdgeS003G015082F02LogY ^ 2))))) + ((q11EdgeS003G015082F02LogUp - q11EdgeS003G015082F02LogDown) / q11EdgeS003G015082F02LogDown)) + ((q11EdgeS003G015082F02LogK : Rat) * L2.hi))) = q11EdgeS003G015082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G015082F02LogValue : QI := ⟨((871080684299 : Rat) / 274877906944), ((3484322737267 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082F02LogValue_exact : logI q11EdgeS003G015082F02LogArgument = q11EdgeS003G015082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082F02LogArgument q11EdgeS003G015082F02LogK q11EdgeS003G015082F02LogPositive q11EdgeS003G015082F02LogValue q11EdgeS003G015082F02LogK_exact q11EdgeS003G015082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F02LogArgument = N3.frac (612342902302929693612128770780369047547653161) (25747031906735761170500941393434354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt7 : (0 : Int) * 25747031906735761170500941393434354025000000 < (612342902302929693612128770780369047547653161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612342902302929693612128770780369047547653160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082F02LogPositive.lo = N3.frac (871080684299) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G015082F02LogPositive.hi = N3.frac (3484322737267) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G015082F02LogValue.lo = N3.frac (871080684299) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G015082F02LogValue.hi = N3.frac (3484322737267) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (871080684299 : Int) * 274877906944 = (871080684299 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G015082F02LogPositive.lo = q11EdgeS003G015082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3484322737267 : Int) * 1099511627776 = (3484322737267 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G015082F02LogPositive.hi = q11EdgeS003G015082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082F02AtanMagnitude : Rat := ((24706245469453238834381 : Rat) / 1394394888850000000000)
def q11EdgeS003G015082F02AtanReduced : Rat := ((1394394888850000000000 : Rat) / 24706245469453238834381)
def q11EdgeS003G015082F02AtanRatio : Rat := ((1394394888850000000000 : Rat) / 24706245469453238834381)
def q11EdgeS003G015082F02AtanDown : Rat := ((31027648371 : Rat) / 549755813888)
def q11EdgeS003G015082F02AtanUp : Rat := ((62055296743 : Rat) / 1099511627776)
def q11EdgeS003G015082F02AtanIndex : Nat := 0
theorem q11EdgeS003G015082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082F02AtanArgument = q11EdgeS003G015082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082F02AtanArgument = N3.frac (24706245469453238834381) (1394394888850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (0 : Int) * 1394394888850000000000 ≤ (24706245469453238834381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24706245469453238834381 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082F02AtanMagnitude = N3.frac (24706245469453238834381) (1394394888850000000000) := rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24706245469453238834381 : Int) * 1394394888850000000000 = (24706245469453238834381 : Int) * 1394394888850000000000 := rfl
  have hBridge11 : q11EdgeS003G015082F02AtanArgument = q11EdgeS003G015082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082F02AtanMagnitude = q11EdgeS003G015082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G015082F02AtanMagnitude = N3.frac (24706245469453238834381) (1394394888850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (1 : Int) * 1394394888850000000000 < (24706245469453238834381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23311850580603238834380 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24706245469453238834381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24706245469453238834381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1394394888850000000000 * (24706245469453238834381 : Int) = (1394394888850000000000 : Int) * 1 * (24706245469453238834381 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082F02AtanMagnitude) = N3.frac (1394394888850000000000) (24706245469453238834381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082F02AtanReduced = N3.frac (1394394888850000000000) (24706245469453238834381) := rfl
  have hInt14 : (24706245469453238834381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24706245469453238834381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1394394888850000000000 : Int) * 24706245469453238834381 = (1394394888850000000000 : Int) * 24706245469453238834381 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082F02AtanMagnitude) = q11EdgeS003G015082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082F02AtanIndex_exact : atIdx q11EdgeS003G015082F02AtanReduced = q11EdgeS003G015082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G015082F02AtanReduced = N3.frac (1394394888850000000000) (24706245469453238834381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24706245469453238834381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24706245469453238834380 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1394394888850000000000 : Int) * 8 < (1 : Int) * 24706245469453238834381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13551086358653238834380 rfl
  have hBridge13 : q11EdgeS003G015082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G015082F02AtanIndex]
theorem q11EdgeS003G015082F02AtanRatio_exact : (q11EdgeS003G015082F02AtanReduced - (q11EdgeS003G015082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082F02AtanReduced * ((q11EdgeS003G015082F02AtanIndex : Rat) / 4)) = q11EdgeS003G015082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G015082F02AtanReduced = N3.frac (1394394888850000000000) (24706245469453238834381) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G015082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G015082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G015082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24706245469453238834381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24706245469453238834381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1394394888850000000000 : Int) * 1 - (0 : Int) * 24706245469453238834381) * (24706245469453238834381 : Int) = (1394394888850000000000 : Int) * 24706245469453238834381 * 1 := rfl
  have hBridge16 : (q11EdgeS003G015082F02AtanReduced - ((q11EdgeS003G015082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1394394888850000000000) (24706245469453238834381) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24706245469453238834381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394394888850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24706245469453238834381 * 1 := rfl
  have hBridge22 : (q11EdgeS003G015082F02AtanReduced * ((q11EdgeS003G015082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082F02AtanReduced * ((q11EdgeS003G015082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24706245469453238834381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24706245469453238834381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1394394888850000000000 : Int) * 1 * (24706245469453238834381 : Int) = (1394394888850000000000 : Int) * 24706245469453238834381 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082F02AtanReduced - ((q11EdgeS003G015082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082F02AtanReduced * ((q11EdgeS003G015082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1394394888850000000000) (24706245469453238834381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082F02AtanRatio = N3.frac (1394394888850000000000) (24706245469453238834381) := rfl
  have hInt35 : (24706245469453238834381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24706245469453238834381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1394394888850000000000 : Int) * 24706245469453238834381 = (1394394888850000000000 : Int) * 24706245469453238834381 := rfl
  have hBridge38 : ((q11EdgeS003G015082F02AtanReduced - ((q11EdgeS003G015082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082F02AtanReduced * ((q11EdgeS003G015082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082F02AtanDown_exact : rdn q11EdgeS003G015082F02AtanRatio = q11EdgeS003G015082F02AtanDown := by
  have hBridge1 : q11EdgeS003G015082F02AtanRatio = N3.frac (1394394888850000000000) (24706245469453238834381) := rfl
  have hInt2 : 0 < (24706245469453238834381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62055296742 : Int) * 24706245469453238834381 ≤ (1394394888850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14384260337088853113298 rfl
  have hInt4 : (1394394888850000000000 : Int) * 1099511627776 < ((62055296742 : Int)+1) * 24706245469453238834381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10321985132364385721082 rfl
  have hBridge5 : (rdn q11EdgeS003G015082F02AtanRatio) = N3.frac (62055296742) 1099511627776 := root129_rdn_cert (62055296742 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62055296742 : Int) * 549755813888 = (31027648371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082F02AtanRatio) = q11EdgeS003G015082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082F02AtanUp_exact : rup q11EdgeS003G015082F02AtanRatio = q11EdgeS003G015082F02AtanUp := by
  have hBridge1 : q11EdgeS003G015082F02AtanRatio = N3.frac (1394394888850000000000) (24706245469453238834381) := rfl
  have hInt2 : 0 < (24706245469453238834381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62055296743 : Int)-1) * 24706245469453238834381 < (1394394888850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14384260337088853113297 rfl
  have hInt4 : (1394394888850000000000 : Int) * 1099511627776 ≤ (62055296743 : Int) * 24706245469453238834381 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10321985132364385721083 rfl
  have hBridge5 : (rup q11EdgeS003G015082F02AtanRatio) = N3.frac (62055296743) 1099511627776 := root129_rup_cert (62055296743 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082F02AtanUp = N3.frac (62055296743) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62055296743 : Int) * 1099511627776 = (62055296743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082F02AtanRatio) = q11EdgeS003G015082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082F02AtanH0 : Rat := ((969836547508842032039624358824977153929302841987823201858406142262445819889623428899908721626690683283392467712642736773 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G015082F02AtanH1 : Rat := ((3206198748529240162326646551429715236140214560992114633178288972651042967642881379195562302804361 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G015082F02AtanH2 : Rat := ((2120913231104494479321899644841504503454871288586184659700166207449612213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G015082F02AtanH3 : Rat := ((1002299515484330884809824907285421866362642338551 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G015082F02AtanH4 : Rat := ((3315881569269320459859215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G015082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082F02AtanP1 : Rat := ((962714963434418953641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G015082F02AtanP2 : Rat := ((926820100820534622950707887848541307156881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G015082F02AtanP3 : Rat := ((892263579471725477586112471502375578682916820453661628653153721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G015082F02AtanP4 : Rat := ((858995499284985963266551826834008037986830285672349088106658975992402266591545648161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G015082F02AtanP5 : Rat := ((826967820684475714063389766931712362419520710614757175319716941147918746517835937000784125053988755904201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G015082F02AtanP6 : Rat := ((796134295251696167095462915242336181409372818979892019469897382123379996790704842196946820017925593545206385232845359256145841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G015082F02AtanH6_exact : hsum (-q11EdgeS003G015082F02AtanDown ^ 2) 6 0 = q11EdgeS003G015082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge8 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (-962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082F02AtanH5_exact : hsum (-q11EdgeS003G015082F02AtanDown ^ 2) 5 1 = q11EdgeS003G015082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge8 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (-962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-962714963434418953641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH6)) = q11EdgeS003G015082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F02AtanDown ^ 2) 5 0 q11EdgeS003G015082F02AtanH6 q11EdgeS003G015082F02AtanH5 q11EdgeS003G015082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_269aa457542c0565 : q11EdgeS003G015082F02AtanH4 = N3.frac (3315881569269320459859215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanH4_exact : hsum (-q11EdgeS003G015082F02AtanDown ^ 2) 4 2 = q11EdgeS003G015082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge8 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (-962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F02AtanH4 = N3.frac (3315881569269320459859215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_269aa457542c0565
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-962714963434418953641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-962714963434418953641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH5) = N3.frac (-962714963434418953641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-962714963434418953641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315881569269320459859215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH5)) = N3.frac (3315881569269320459859215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315881569269320459859215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315881569269320459859215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH5)) = q11EdgeS003G015082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F02AtanDown ^ 2) 4 1 q11EdgeS003G015082F02AtanH5 q11EdgeS003G015082F02AtanH4 q11EdgeS003G015082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7376aeb092c3db35 : q11EdgeS003G015082F02AtanH3 = N3.frac (1002299515484330884809824907285421866362642338551) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanH3_exact : hsum (-q11EdgeS003G015082F02AtanDown ^ 2) 3 3 = q11EdgeS003G015082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge8 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (-962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F02AtanH3 = N3.frac (1002299515484330884809824907285421866362642338551) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7376aeb092c3db35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F02AtanH4 = N3.frac (3315881569269320459859215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_269aa457542c0565
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-962714963434418953641 : Int) * (3315881569269320459859215 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-354694311523553065029773601003244235830183535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH4) = N3.frac (-354694311523553065029773601003244235830183535) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-354694311523553065029773601003244235830183535 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002299515484330884809824907285421866362642338551 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH4)) = N3.frac (1002299515484330884809824907285421866362642338551) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002299515484330884809824907285421866362642338551 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002299515484330884809824907285421866362642338551 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH4)) = q11EdgeS003G015082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F02AtanDown ^ 2) 3 2 q11EdgeS003G015082F02AtanH4 q11EdgeS003G015082F02AtanH3 q11EdgeS003G015082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2c1845094ce430ac : q11EdgeS003G015082F02AtanH2 = N3.frac (2120913231104494479321899644841504503454871288586184659700166207449612213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanH2_exact : hsum (-q11EdgeS003G015082F02AtanDown ^ 2) 2 4 = q11EdgeS003G015082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge8 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (-962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F02AtanH2 = N3.frac (2120913231104494479321899644841504503454871288586184659700166207449612213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2c1845094ce430ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F02AtanH3 = N3.frac (1002299515484330884809824907285421866362642338551) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7376aeb092c3db35
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-962714963434418953641 : Int) * (1002299515484330884809824907285421866362642338551 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-964928741399833441601032147963867180014054968458879857978250696114191 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH3) = N3.frac (-964928741399833441601032147963867180014054968458879857978250696114191) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-964928741399833441601032147963867180014054968458879857978250696114191 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120913231104494479321899644841504503454871288586184659700166207449612213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH3)) = N3.frac (2120913231104494479321899644841504503454871288586184659700166207449612213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120913231104494479321899644841504503454871288586184659700166207449612213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120913231104494479321899644841504503454871288586184659700166207449612213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH3)) = q11EdgeS003G015082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F02AtanDown ^ 2) 2 3 q11EdgeS003G015082F02AtanH3 q11EdgeS003G015082F02AtanH2 q11EdgeS003G015082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0dbea9e58b475253 : q11EdgeS003G015082F02AtanH1 = N3.frac (3206198748529240162326646551429715236140214560992114633178288972651042967642881379195562302804361) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanH1_exact : hsum (-q11EdgeS003G015082F02AtanDown ^ 2) 1 5 = q11EdgeS003G015082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge8 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (-962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F02AtanH1 = N3.frac (3206198748529240162326646551429715236140214560992114633178288972651042967642881379195562302804361) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0dbea9e58b475253
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F02AtanH2 = N3.frac (2120913231104494479321899644841504503454871288586184659700166207449612213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2c1845094ce430ac
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-962714963434418953641 : Int) * (2120913231104494479321899644841504503454871288586184659700166207449612213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2041834903730338758413853788112582903836345694440065541626356787614055610636690995802674417533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH2) = N3.frac (-2041834903730338758413853788112582903836345694440065541626356787614055610636690995802674417533) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2041834903730338758413853788112582903836345694440065541626356787614055610636690995802674417533 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3206198748529240162326646551429715236140214560992114633178288972651042967642881379195562302804361 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH2)) = N3.frac (3206198748529240162326646551429715236140214560992114633178288972651042967642881379195562302804361) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3206198748529240162326646551429715236140214560992114633178288972651042967642881379195562302804361 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3206198748529240162326646551429715236140214560992114633178288972651042967642881379195562302804361 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH2)) = q11EdgeS003G015082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F02AtanDown ^ 2) 1 4 q11EdgeS003G015082F02AtanH2 q11EdgeS003G015082F02AtanH1 q11EdgeS003G015082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aa709b89c7b7d43c : q11EdgeS003G015082F02AtanH0 = N3.frac (969836547508842032039624358824977153929302841987823201858406142262445819889623428899908721626690683283392467712642736773) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanH0_exact : hsum (-q11EdgeS003G015082F02AtanDown ^ 2) 0 6 = q11EdgeS003G015082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge8 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (-962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F02AtanH0 = N3.frac (969836547508842032039624358824977153929302841987823201858406142262445819889623428899908721626690683283392467712642736773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aa709b89c7b7d43c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F02AtanH1 = N3.frac (3206198748529240162326646551429715236140214560992114633178288972651042967642881379195562302804361) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0dbea9e58b475253
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-962714963434418953641 : Int) * (3206198748529240162326646551429715236140214560992114633178288972651042967642881379195562302804361 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1028885170317935750931189242561490227861933636445404039839807218168764560067840565338798893673638106082845968517209467 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH1) = N3.frac (-1028885170317935750931189242561490227861933636445404039839807218168764560067840565338798893673638106082845968517209467) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1028885170317935750931189242561490227861933636445404039839807218168764560067840565338798893673638106082845968517209467 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969836547508842032039624358824977153929302841987823201858406142262445819889623428899908721626690683283392467712642736773 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH1)) = N3.frac (969836547508842032039624358824977153929302841987823201858406142262445819889623428899908721626690683283392467712642736773) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969836547508842032039624358824977153929302841987823201858406142262445819889623428899908721626690683283392467712642736773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969836547508842032039624358824977153929302841987823201858406142262445819889623428899908721626690683283392467712642736773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082F02AtanDown ^ 2)) * q11EdgeS003G015082F02AtanH1)) = q11EdgeS003G015082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F02AtanDown ^ 2) 0 5 q11EdgeS003G015082F02AtanH1 q11EdgeS003G015082F02AtanH0 q11EdgeS003G015082F02AtanH1_exact hBridge33
theorem q11EdgeS003G015082F02AtanP0_exact : (q11EdgeS003G015082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G015082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eadacc9aacae954c : q11EdgeS003G015082F02AtanP1 = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanP1_exact : (q11EdgeS003G015082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G015082F02AtanP1 = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eadacc9aacae954c
  have hBridge2 : q11EdgeS003G015082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge10 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (962714963434418953641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F02AtanP0 * (q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (962714963434418953641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (962714963434418953641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F02AtanP0 * (q11EdgeS003G015082F02AtanDown ^ 2)) = q11EdgeS003G015082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F02AtanDown ^ 2) 0 q11EdgeS003G015082F02AtanP0 q11EdgeS003G015082F02AtanP1 q11EdgeS003G015082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_53333943b223d16b : q11EdgeS003G015082F02AtanP2 = N3.frac (926820100820534622950707887848541307156881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanP2_exact : (q11EdgeS003G015082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G015082F02AtanP2 = N3.frac (926820100820534622950707887848541307156881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53333943b223d16b
  have hBridge2 : q11EdgeS003G015082F02AtanP1 = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eadacc9aacae954c
  have hBridge3 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge10 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (962714963434418953641 : Int) * (962714963434418953641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (926820100820534622950707887848541307156881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F02AtanP1 * (q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (926820100820534622950707887848541307156881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (926820100820534622950707887848541307156881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (926820100820534622950707887848541307156881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F02AtanP1 * (q11EdgeS003G015082F02AtanDown ^ 2)) = q11EdgeS003G015082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F02AtanDown ^ 2) 1 q11EdgeS003G015082F02AtanP1 q11EdgeS003G015082F02AtanP2 q11EdgeS003G015082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d09d23727805eac4 : q11EdgeS003G015082F02AtanP3 = N3.frac (892263579471725477586112471502375578682916820453661628653153721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanP3_exact : (q11EdgeS003G015082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G015082F02AtanP3 = N3.frac (892263579471725477586112471502375578682916820453661628653153721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d09d23727805eac4
  have hBridge2 : q11EdgeS003G015082F02AtanP2 = N3.frac (926820100820534622950707887848541307156881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53333943b223d16b
  have hBridge3 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge10 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (926820100820534622950707887848541307156881 : Int) * (962714963434418953641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (892263579471725477586112471502375578682916820453661628653153721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F02AtanP2 * (q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (892263579471725477586112471502375578682916820453661628653153721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (892263579471725477586112471502375578682916820453661628653153721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (892263579471725477586112471502375578682916820453661628653153721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F02AtanP2 * (q11EdgeS003G015082F02AtanDown ^ 2)) = q11EdgeS003G015082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F02AtanDown ^ 2) 2 q11EdgeS003G015082F02AtanP2 q11EdgeS003G015082F02AtanP3 q11EdgeS003G015082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_afa8e05a28b8a7b7 : q11EdgeS003G015082F02AtanP4 = N3.frac (858995499284985963266551826834008037986830285672349088106658975992402266591545648161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanP4_exact : (q11EdgeS003G015082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G015082F02AtanP4 = N3.frac (858995499284985963266551826834008037986830285672349088106658975992402266591545648161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_afa8e05a28b8a7b7
  have hBridge2 : q11EdgeS003G015082F02AtanP3 = N3.frac (892263579471725477586112471502375578682916820453661628653153721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d09d23727805eac4
  have hBridge3 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge10 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (892263579471725477586112471502375578682916820453661628653153721 : Int) * (962714963434418953641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (858995499284985963266551826834008037986830285672349088106658975992402266591545648161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F02AtanP3 * (q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (858995499284985963266551826834008037986830285672349088106658975992402266591545648161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (858995499284985963266551826834008037986830285672349088106658975992402266591545648161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (858995499284985963266551826834008037986830285672349088106658975992402266591545648161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F02AtanP3 * (q11EdgeS003G015082F02AtanDown ^ 2)) = q11EdgeS003G015082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F02AtanDown ^ 2) 3 q11EdgeS003G015082F02AtanP3 q11EdgeS003G015082F02AtanP4 q11EdgeS003G015082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_65fb3152257316b5 : q11EdgeS003G015082F02AtanP5 = N3.frac (826967820684475714063389766931712362419520710614757175319716941147918746517835937000784125053988755904201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanP5_exact : (q11EdgeS003G015082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G015082F02AtanP5 = N3.frac (826967820684475714063389766931712362419520710614757175319716941147918746517835937000784125053988755904201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_65fb3152257316b5
  have hBridge2 : q11EdgeS003G015082F02AtanP4 = N3.frac (858995499284985963266551826834008037986830285672349088106658975992402266591545648161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_afa8e05a28b8a7b7
  have hBridge3 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge10 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (858995499284985963266551826834008037986830285672349088106658975992402266591545648161 : Int) * (962714963434418953641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (826967820684475714063389766931712362419520710614757175319716941147918746517835937000784125053988755904201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F02AtanP4 * (q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (826967820684475714063389766931712362419520710614757175319716941147918746517835937000784125053988755904201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (826967820684475714063389766931712362419520710614757175319716941147918746517835937000784125053988755904201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (826967820684475714063389766931712362419520710614757175319716941147918746517835937000784125053988755904201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F02AtanP4 * (q11EdgeS003G015082F02AtanDown ^ 2)) = q11EdgeS003G015082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F02AtanDown ^ 2) 4 q11EdgeS003G015082F02AtanP4 q11EdgeS003G015082F02AtanP5 q11EdgeS003G015082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2306e2750f712ce4 : q11EdgeS003G015082F02AtanP6 = N3.frac (796134295251696167095462915242336181409372818979892019469897382123379996790704842196946820017925593545206385232845359256145841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanP6_exact : (q11EdgeS003G015082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G015082F02AtanP6 = N3.frac (796134295251696167095462915242336181409372818979892019469897382123379996790704842196946820017925593545206385232845359256145841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2306e2750f712ce4
  have hBridge2 : q11EdgeS003G015082F02AtanP5 = N3.frac (826967820684475714063389766931712362419520710614757175319716941147918746517835937000784125053988755904201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_65fb3152257316b5
  have hBridge3 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31027648371 : Int) * (31027648371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (962714963434418953641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F02AtanDown ^ 2) = (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanDown) := pow_two q11EdgeS003G015082F02AtanDown
  have hBridge10 : (q11EdgeS003G015082F02AtanDown ^ 2) = N3.frac (962714963434418953641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (826967820684475714063389766931712362419520710614757175319716941147918746517835937000784125053988755904201 : Int) * (962714963434418953641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (796134295251696167095462915242336181409372818979892019469897382123379996790704842196946820017925593545206385232845359256145841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F02AtanP5 * (q11EdgeS003G015082F02AtanDown ^ 2)) = N3.frac (796134295251696167095462915242336181409372818979892019469897382123379996790704842196946820017925593545206385232845359256145841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (796134295251696167095462915242336181409372818979892019469897382123379996790704842196946820017925593545206385232845359256145841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (796134295251696167095462915242336181409372818979892019469897382123379996790704842196946820017925593545206385232845359256145841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F02AtanP5 * (q11EdgeS003G015082F02AtanDown ^ 2)) = q11EdgeS003G015082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F02AtanDown ^ 2) 5 q11EdgeS003G015082F02AtanP5 q11EdgeS003G015082F02AtanP6 q11EdgeS003G015082F02AtanP5_exact hBridge19
def q11EdgeS003G015082F02AtanSeries : QI := ⟨((118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141 : Rat) / (5005 * 2 ^ 507)), ((118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G015082F02AtanShifted : QI := ⟨((118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141 : Rat) / (5005 * 2 ^ 507)), ((118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G015082F02AtanPositive : QI := ⟨((60574172802962382678440943393001835706804363670058719602189748851265972299140039236040931139685819715453442539050460325593496573705769823650521695515208251200062851920969 : Rat) / (95462799072265625 * 2 ^ 507)), ((60574172802998761319582509559956160150899433497206276746641502178727048346085578593866553317023189600164958717421394903439466167909383064865671681248126097899365943724983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G015082F02AtanValue : QI := ⟨((1665119293209 : Rat) / 1099511627776), ((1665119293211 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_33ade48774710f3c : q11EdgeS003G015082F02AtanSeries.lo = N3.frac (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac1125cff3358360 : q11EdgeS003G015082F02AtanSeries.hi = N3.frac (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanSeries_exact : atser q11EdgeS003G015082F02AtanRatio = q11EdgeS003G015082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082F02AtanRatio q11EdgeS003G015082F02AtanDown q11EdgeS003G015082F02AtanUp q11EdgeS003G015082F02AtanH0 q11EdgeS003G015082F02AtanP6 q11EdgeS003G015082F02AtanSeries
    q11EdgeS003G015082F02AtanDown_exact q11EdgeS003G015082F02AtanUp_exact q11EdgeS003G015082F02AtanH0_exact q11EdgeS003G015082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F02AtanDown = N3.frac (31027648371) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G015082F02AtanUp = N3.frac (62055296743) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G015082F02AtanH0 = N3.frac (969836547508842032039624358824977153929302841987823201858406142262445819889623428899908721626690683283392467712642736773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aa709b89c7b7d43c
  have hBridge7 : q11EdgeS003G015082F02AtanP6 = N3.frac (796134295251696167095462915242336181409372818979892019469897382123379996790704842196946820017925593545206385232845359256145841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2306e2750f712ce4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (31027648371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31027648371 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G015082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (31027648371 : Int) * (969836547508842032039624358824977153929302841987823201858406142262445819889623428899908721626690683283392467712642736773 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (30091747373448986583510580544547721864226749574369152970977979512625771297974033783509687168629081649298829232177849507739755246783 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanH0) = N3.frac (30091747373448986583510580544547721864226749574369152970977979512625771297974033783509687168629081649298829232177849507739755246783) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31027648371 : Int) * (796134295251696167095462915242336181409372818979892019469897382123379996790704842196946820017925593545206385232845359256145841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (24702174969163523613966483723609783289340887030953124499661061791977655878437098324933909061302819233362131013628692766818863275242075011 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanP6) = N3.frac (24702174969163523613966483723609783289340887030953124499661061791977655878437098324933909061302819233362131013628692766818863275242075011) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (24702174969163523613966483723609783289340887030953124499661061791977655878437098324933909061302819233362131013628692766818863275242075011 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (24702174969163523613966483723609783289340887030953124499661061791977655878437098324933909061302819233362131013628692766818863275242075011 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanP6) / (13 : Rat)) = N3.frac (24702174969163523613966483723609783289340887030953124499661061791977655878437098324933909061302819233362131013628692766818863275242075011) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((30091747373448986583510580544547721864226749574369152970977979512625771297974033783509687168629081649298829232177849507739755246783 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (24702174969163523613966483723609783289340887030953124499661061791977655878437098324933909061302819233362131013628692766818863275242075011 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanH0) - ((q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanP6) / (13 : Rat))) = N3.frac (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((30091747373448986583510580544547721864226749574369152970977979512625771297974033783509687168629081649298829232177849507739755246783 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (24702174969163523613966483723609783289340887030953124499661061791977655878437098324933909061302819233362131013628692766818863275242075011 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (118230743660520347155188112019397688947150719903956855446585525334518555029485333010860435298536628591177517834216534643256560873098599385540211225480132611 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanH0) + ((q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanP6) / (13 : Rat))) = N3.frac (118230743660520347155188112019397688947150719903956855446585525334518555029485333010860435298536628591177517834216534643256560873098599385540211225480132611) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62055296743 : Int) * 549755813888 - (31027648371 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G015082F02AtanUp - q11EdgeS003G015082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((118230743660520347155188112019397688947150719903956855446585525334518555029485333010860435298536628591177517834216534643256560873098599385540211225480132611 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanH0) + ((q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G015082F02AtanUp - q11EdgeS003G015082F02AtanDown)) = N3.frac (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G015082F02AtanSeries.lo = N3.frac (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33ade48774710f3c
  have hBridge52 : q11EdgeS003G015082F02AtanSeries.hi = N3.frac (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac1125cff3358360
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanH0) - ((q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanP6) / (13 : Rat))) = q11EdgeS003G015082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanH0) + ((q11EdgeS003G015082F02AtanDown * q11EdgeS003G015082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G015082F02AtanUp - q11EdgeS003G015082F02AtanDown)) = q11EdgeS003G015082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_00fdbb404353b5e9 : q11EdgeS003G015082F02AtanShifted.lo = N3.frac (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d434ddd06113d9a : q11EdgeS003G015082F02AtanShifted.hi = N3.frac (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanShifted_exact : atanS q11EdgeS003G015082F02AtanReduced = q11EdgeS003G015082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082F02AtanReduced q11EdgeS003G015082F02AtanRatio q11EdgeS003G015082F02AtanIndex q11EdgeS003G015082F02AtanSeries q11EdgeS003G015082F02AtanShifted
    q11EdgeS003G015082F02AtanIndex_exact q11EdgeS003G015082F02AtanRatio_exact q11EdgeS003G015082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F02AtanSeries.lo = N3.frac (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33ade48774710f3c
  have hBridge5 : q11EdgeS003G015082F02AtanSeries.hi = N3.frac (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac1125cff3358360
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G015082F02AtanSeries.lo) = N3.frac (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G015082F02AtanSeries.hi) = N3.frac (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G015082F02AtanShifted.lo = N3.frac (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00fdbb404353b5e9
  have hBridge17 : q11EdgeS003G015082F02AtanShifted.hi = N3.frac (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d434ddd06113d9a
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G015082F02AtanSeries.lo) = q11EdgeS003G015082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G015082F02AtanSeries.hi) = q11EdgeS003G015082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G015082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2e4a8347c1c22bbf : q11EdgeS003G015082F02AtanPositive.lo = N3.frac (60574172802962382678440943393001835706804363670058719602189748851265972299140039236040931139685819715453442539050460325593496573705769823650521695515208251200062851920969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4b3548465ce5359 : q11EdgeS003G015082F02AtanPositive.hi = N3.frac (60574172802998761319582509559956160150899433497206276746641502178727048346085578593866553317023189600164958717421394903439466167909383064865671681248126097899365943724983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F02AtanPositive_exact : atanP q11EdgeS003G015082F02AtanMagnitude = q11EdgeS003G015082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082F02AtanMagnitude q11EdgeS003G015082F02AtanReduced q11EdgeS003G015082F02AtanShifted q11EdgeS003G015082F02AtanPositive
    q11EdgeS003G015082F02AtanReduced_exact q11EdgeS003G015082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F02AtanMagnitude = N3.frac (24706245469453238834381) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (1 : Int) * 1394394888850000000000 < (24706245469453238834381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23311850580603238834380 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082F02AtanShifted.lo = N3.frac (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00fdbb404353b5e9
  have hBridge24 : q11EdgeS003G015082F02AtanShifted.hi = N3.frac (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d434ddd06113d9a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (118230743662427616624711005222286469969503600441099401064754248553518809006893168161347853136512963069428589283881443553200730812990166416579620144908597251 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60574172802962382678440943393001835706804363670058719602189748851265972299140039236040931139685819715453442539050460325593496573705769823650521695515208251200062851920969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082F02AtanShifted.hi) = N3.frac (60574172802962382678440943393001835706804363670058719602189748851265972299140039236040931139685819715453442539050460325593496573705769823650521695515208251200062851920969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (118230743660520328134513385763484506192958252724423722654102511500612690290467753188065408901970918392067540631045724954415680379005168935015489289082374141 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60574172802998761319582509559956160150899433497206276746641502178727048346085578593866553317023189600164958717421394903439466167909383064865671681248126097899365943724983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082F02AtanShifted.lo) = N3.frac (60574172802998761319582509559956160150899433497206276746641502178727048346085578593866553317023189600164958717421394903439466167909383064865671681248126097899365943724983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082F02AtanPositive.lo = N3.frac (60574172802962382678440943393001835706804363670058719602189748851265972299140039236040931139685819715453442539050460325593496573705769823650521695515208251200062851920969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e4a8347c1c22bbf
  have hBridge46 : q11EdgeS003G015082F02AtanPositive.hi = N3.frac (60574172802998761319582509559956160150899433497206276746641502178727048346085578593866553317023189600164958717421394903439466167909383064865671681248126097899365943724983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4b3548465ce5359
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60574172802962382678440943393001835706804363670058719602189748851265972299140039236040931139685819715453442539050460325593496573705769823650521695515208251200062851920969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60574172802962382678440943393001835706804363670058719602189748851265972299140039236040931139685819715453442539050460325593496573705769823650521695515208251200062851920969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082F02AtanShifted.hi) = q11EdgeS003G015082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60574172802998761319582509559956160150899433497206276746641502178727048346085578593866553317023189600164958717421394903439466167909383064865671681248126097899365943724983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60574172802998761319582509559956160150899433497206276746641502178727048346085578593866553317023189600164958717421394903439466167909383064865671681248126097899365943724983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082F02AtanShifted.lo) = q11EdgeS003G015082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082F02AtanValue_exact : atanI q11EdgeS003G015082F02AtanArgument = q11EdgeS003G015082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082F02AtanArgument q11EdgeS003G015082F02AtanMagnitude q11EdgeS003G015082F02AtanPositive q11EdgeS003G015082F02AtanValue
    q11EdgeS003G015082F02AtanMagnitude_exact q11EdgeS003G015082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F02AtanArgument = N3.frac (24706245469453238834381) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (0 : Int) * 1394394888850000000000 ≤ (24706245469453238834381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24706245469453238834381 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082F02AtanPositive.lo = N3.frac (60574172802962382678440943393001835706804363670058719602189748851265972299140039236040931139685819715453442539050460325593496573705769823650521695515208251200062851920969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e4a8347c1c22bbf
  have hBridge10 : q11EdgeS003G015082F02AtanPositive.hi = N3.frac (60574172802998761319582509559956160150899433497206276746641502178727048346085578593866553317023189600164958717421394903439466167909383064865671681248126097899365943724983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4b3548465ce5359
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1665119293209 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60574172802962382678440943393001835706804363670058719602189748851265972299140039236040931139685819715453442539050460325593496573705769823650521695515208251200062851920969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18661979612506803136653399695489284736395833720400660302195877662067458151385928666616272982078739988157926862670095234481161740809714311713167256172211749133473697234944 rfl
  have hInt13 : (60574172802962382678440943393001835706804363670058719602189748851265972299140039236040931139685819715453442539050460325593496573705769823650521695515208251200062851920969 : Int) * 1099511627776 < ((1665119293209 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21336360212981942125592729290404596505899804561937082059532328630220504863763964270861185055253169939918703640402263543353634081973870630259267510880588250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G015082F02AtanPositive.lo) = N3.frac (1665119293209) 1099511627776 := root129_rdn_cert (1665119293209 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1665119293211 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60574172802998761319582509559956160150899433497206276746641502178727048346085578593866553317023189600164958717421394903439466167909383064865671681248126097899365943724983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18662378724860436956365520478991940437493706276188586114419757027392867281359599893315714398507439513666337973423152780463335147243022414924410499550983023354471207927807 rfl
  have hInt17 : (60574172802998761319582509559956160150899433497206276746641502178727048346085578593866553317023189600164958717421394903439466167909383064865671681248126097899365943724983 : Int) * 1099511627776 ≤ (1665119293211 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21335961100628308305880608506901940804801932006149156247308449264895095733790293044161743638824470414410292529649205997371460675540562527048024267501816976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G015082F02AtanPositive.hi) = N3.frac (1665119293211) 1099511627776 := root129_rup_cert (1665119293211 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082F02AtanValue.lo = N3.frac (1665119293209) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G015082F02AtanValue.hi = N3.frac (1665119293211) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665119293209 : Int) * 1099511627776 = (1665119293209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082F02AtanPositive.lo) = q11EdgeS003G015082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665119293211 : Int) * 1099511627776 = (1665119293211 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082F02AtanPositive.hi) = q11EdgeS003G015082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082F02 : EV := ⟨⟨((224166660605 : Rat) / 68719476736), ((3586666569855 : Rat) / 1099511627776)⟩, ⟨((871080684299 : Rat) / 549755813888), ((3484322737267 : Rat) / 2199023255552)⟩, ⟨((1665119293209 : Rat) / 1099511627776), ((1665119293211 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G015082F02AtU_exact : edge q11EdgeS003G015082F02U q11EdgeS003G015082Y = q11EdgeS003G015082F02 := by
  refine q11Edge082_exact q11EdgeS003G015082F02U q11EdgeS003G015082Y q11EdgeS003G015082F02LogArgument q11EdgeS003G015082F02AtanArgument q11EdgeS003G015082F02LogValue q11EdgeS003G015082F02AtanValue q11EdgeS003G015082F02
    q11EdgeS003G015082F02LogArgument_exact q11EdgeS003G015082F02AtanArgument_exact q11EdgeS003G015082F02LogValue_exact q11EdgeS003G015082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F02U = N3.frac (24706245469453238834381) (5074153319198756845000) := rfl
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
  have hInt18 : (0 : Int) * 5074153319198756845000 ≤ (24706245469453238834381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24706245469453238834381 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082F02LogValue.lo = N3.frac (871080684299) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G015082F02LogValue.hi = N3.frac (3484322737267) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (871080684299 : Int) * (549755813888 : Int) = (871080684299 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.lo) = N3.frac (871080684299) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3484322737267 : Int) * (2199023255552 : Int) = (3484322737267 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.hi) = N3.frac (3484322737267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082F02AtanValue.lo = N3.frac (1665119293209) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G015082F02AtanValue.hi = N3.frac (1665119293211) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((871080684299 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (321324870411 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.lo) - (1 : Rat)) = N3.frac (321324870411) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2789545287788609225360786063360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24706245469453238834381 : Int) * (321324870411 : Int) * (2789545287788609225360786063360000 : Int) = (7938731123814417827481707516400591 : Int) * 5074153319198756845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.lo) - (1 : Rat))) = N3.frac (7938731123814417827481707516400591) (2789545287788609225360786063360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (1665119293209 : Int) * (8717329024339403829252456448 : Int) = (3627865362150240804405703125 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082F02AtanValue.lo) = N3.frac (3627865362150240804405703125) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2789545287788609225360786063360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2789545287788609225360786063360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7938731123814417827481707516400591 : Int) * 8717329024339403829252456448 + (3627865362150240804405703125 : Int) * 2789545287788609225360786063360000) * (2789545287788609225360786063360000 : Int) = (9099648039702494884891532516400591 : Int) * 2789545287788609225360786063360000 * 8717329024339403829252456448 := rfl
  have hBridge57 : ((q11EdgeS003G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F02AtanValue.lo)) = N3.frac (9099648039702494884891532516400591) (2789545287788609225360786063360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3484322737267 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1285299481715 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.hi) - (1 : Rat)) = N3.frac (1285299481715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2231636230230887380288628850688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24706245469453238834381 : Int) * (1285299481715 : Int) * (2231636230230887380288628850688000 : Int) = (6350984899402362947651602004568683 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.hi) - (1 : Rat))) = N3.frac (6350984899402362947651602004568683) (2231636230230887380288628850688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (1665119293211 : Int) * (8717329024339403829252456448 : Int) = (3627865362154598288433359375 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082F02AtanValue.hi) = N3.frac (3627865362154598288433359375) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2231636230230887380288628850688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2231636230230887380288628850688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6350984899402362947651602004568683 : Int) * 8717329024339403829252456448 + (3627865362154598288433359375 : Int) * 2231636230230887380288628850688000) * (2231636230230887380288628850688000 : Int) = (7279718432113940109490542004568683 : Int) * 2231636230230887380288628850688000 * 8717329024339403829252456448 := rfl
  have hBridge77 : ((q11EdgeS003G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F02AtanValue.hi)) = N3.frac (7279718432113940109490542004568683) (2231636230230887380288628850688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2789545287788609225360786063360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3586666569680 : Int) * 2789545287788609225360786063360000 ≤ (9099648039702494884891532516400591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2198182352630056047084891973615616 rfl
  have hInt80 : (9099648039702494884891532516400591 : Int) * 1099511627776 < ((3586666569680 : Int)+1) * 2789545287788609225360786063360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 591362935158553178275894089744383 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F02AtanValue.lo))) = N3.frac (3586666569680) 1099511627776 := root129_rdn_cert (3586666569680 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2231636230230887380288628850688000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3586666569855 : Int)-1) * 2231636230230887380288628850688000 < (7279718432113940109490542004568683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420583784529013141783386162987007 rfl
  have hInt84 : (7279718432113940109490542004568683 : Int) * 1099511627776 ≤ (3586666569855 : Int) * 2231636230230887380288628850688000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1811052445701874238505242687700992 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F02AtanValue.hi))) = N3.frac (3586666569855) 1099511627776 := root129_rup_cert (3586666569855 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082F02.g.lo = N3.frac (224166660605) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3586666569680 : Int) * 68719476736 = (224166660605 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F02AtanValue.lo))) = q11EdgeS003G015082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082F02.g.hi = N3.frac (3586666569855) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3586666569855 : Int) * 1099511627776 = (3586666569855 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F02AtanValue.hi))) = q11EdgeS003G015082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082F02.l.lo = N3.frac (871080684299) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871080684299 : Int) * 549755813888 = (871080684299 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.lo) = q11EdgeS003G015082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082F02.l.hi = N3.frac (3484322737267) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3484322737267 : Int) * 2199023255552 = (3484322737267 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F02LogValue.hi) = q11EdgeS003G015082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082F02.a.lo = N3.frac (1665119293209) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1665119293209 : Int) * 1099511627776 = (1665119293209 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G015082F02AtanValue.lo = q11EdgeS003G015082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082F02.a.hi = N3.frac (1665119293211) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1665119293211 : Int) * 1099511627776 = (1665119293211 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G015082F02AtanValue.hi = q11EdgeS003G015082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082F02_exact : edge (q11EdgeS003G015082X + frequencyEdge 2) q11EdgeS003G015082Y = q11EdgeS003G015082F02 := by
  rw [q11EdgeS003G015082F02U_exact]
  exact q11EdgeS003G015082F02AtU_exact

end Li2Lean.P0.Q11Data
end
