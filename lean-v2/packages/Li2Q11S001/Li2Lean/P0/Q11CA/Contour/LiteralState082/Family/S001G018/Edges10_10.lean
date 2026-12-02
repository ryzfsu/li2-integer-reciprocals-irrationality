/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G018.Coordinates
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
def q11EdgeS001G018082F01U : Rat := ((19545605489677994211421 : Rat) / 5010079633781296645000)
def q11EdgeS001G018082F01LogArgument : Rat := ((382294986995693032562203224330458383646839241 : Rat) / 25100897936830131506501887017488256025000000)
def q11EdgeS001G018082F01AtanArgument : Rat := ((19545605489677994211421 : Rat) / 514094385850000000000)
theorem q11EdgeS001G018082F01U_exact : q11EdgeS001G018082X + frequencyEdge 1 = q11EdgeS001G018082F01U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 2 + (3 : Int) * 5010079633781296645000) * (5010079633781296645000 : Int) = (19545605489677994211421 : Int) * 5010079633781296645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G018082X + frequencyEdge 1) = N3.frac (19545605489677994211421) (5010079633781296645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082F01U = N3.frac (19545605489677994211421) (5010079633781296645000) := rfl
  have hInt9 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19545605489677994211421 : Int) * 5010079633781296645000 = (19545605489677994211421 : Int) * 5010079633781296645000 := rfl
  have hBridge12 : (q11EdgeS001G018082X + frequencyEdge 1) = q11EdgeS001G018082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082F01LogArgument_exact : q11EdgeS001G018082F01U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082F01LogArgument := by
  have hBridge1 : q11EdgeS001G018082F01U = N3.frac (19545605489677994211421) (5010079633781296645000) := rfl
  have hInt2 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19545605489677994211421 : Int) * (19545605489677994211421 : Int) * (25100897936830131506501887017488256025000000 : Int) = (382030693958130543881980724330458383646839241 : Int) * 5010079633781296645000 * 5010079633781296645000 := rfl
  have hBridge6 : (q11EdgeS001G018082F01U * q11EdgeS001G018082F01U) = N3.frac (382030693958130543881980724330458383646839241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01U ^ 2) = (q11EdgeS001G018082F01U * q11EdgeS001G018082F01U) := pow_two q11EdgeS001G018082F01U
  have hBridge8 : (q11EdgeS001G018082F01U ^ 2) = N3.frac (382030693958130543881980724330458383646839241) (25100897936830131506501887017488256025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt10 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004035917473205260260075480699530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102818877170000000 : Int) * (102818877170000000 : Int) * (1004035917473205260260075480699530241 : Int) = (10571721502499547208900000000000000 : Int) * 1002015926756259329 * 1002015926756259329 := rfl
  have hBridge14 : (q11EdgeS001G018082Y * q11EdgeS001G018082Y) = N3.frac (10571721502499547208900000000000000) (1004035917473205260260075480699530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G018082Y ^ 2) = (q11EdgeS001G018082Y * q11EdgeS001G018082Y) := pow_two q11EdgeS001G018082Y
  have hBridge16 : (q11EdgeS001G018082Y ^ 2) = N3.frac (10571721502499547208900000000000000) (1004035917473205260260075480699530241) := hBridge15.trans hBridge14
  have hInt17 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004035917473205260260075480699530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((382030693958130543881980724330458383646839241 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 25100897936830131506501887017488256025000000) * (25100897936830131506501887017488256025000000 : Int) = (382294986995693032562203224330458383646839241 : Int) * 25100897936830131506501887017488256025000000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082F01U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (382294986995693032562203224330458383646839241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082F01LogArgument = N3.frac (382294986995693032562203224330458383646839241) (25100897936830131506501887017488256025000000) := rfl
  have hInt23 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382294986995693032562203224330458383646839241 : Int) * 25100897936830131506501887017488256025000000 = (382294986995693032562203224330458383646839241 : Int) * 25100897936830131506501887017488256025000000 := rfl
  have hBridge26 : ((q11EdgeS001G018082F01U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082F01AtanArgument_exact : q11EdgeS001G018082F01U / q11EdgeS001G018082Y = q11EdgeS001G018082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G018082F01U = N3.frac (19545605489677994211421) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19545605489677994211421 : Int) * 1002015926756259329 * (514094385850000000000 : Int) = (19545605489677994211421 : Int) * 5010079633781296645000 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082F01U / q11EdgeS001G018082Y) = N3.frac (19545605489677994211421) (514094385850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082F01AtanArgument = N3.frac (19545605489677994211421) (514094385850000000000) := rfl
  have hInt10 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19545605489677994211421 : Int) * 514094385850000000000 = (19545605489677994211421 : Int) * 514094385850000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082F01U / q11EdgeS001G018082Y) = q11EdgeS001G018082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082F01LogK : Int := 4
def q11EdgeS001G018082F01LogDown : Rat := ((1046620385105 : Rat) / 1099511627776)
def q11EdgeS001G018082F01LogUp : Rat := ((523310192553 : Rat) / 549755813888)
def q11EdgeS001G018082F01LogY : Rat := ((-52891242671 : Rat) / 2146132012881)
theorem q11EdgeS001G018082F01LogK_exact : logRed q11EdgeS001G018082F01LogArgument = q11EdgeS001G018082F01LogK := by
  have hBridge1 : q11EdgeS001G018082F01LogArgument = N3.frac (382294986995693032562203224330458383646839241) (25100897936830131506501887017488256025000000) := rfl
  have hInt2 : (25100897936830131506501887017488256025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4511956816915698322124410060705178429274361 : Int) * 382294986995693032562203224330458383646839241 + (-68718596322285366515485690139387044270313554 : Int) * 25100897936830131506501887017488256025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082F01LogArgument.num = (382294986995693032562203224330458383646839241 : Int) ∧ q11EdgeS001G018082F01LogArgument.den = (25100897936830131506501887017488256025000000 : Nat) := N3.canonical hInt2 (4511956816915698322124410060705178429274361) (-68718596322285366515485690139387044270313554) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382294986995693032562203224330458383646839241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382294986995693032562203224330458383646839241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382294986995693032562203224330458383646839241 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25100897936830131506501887017488256025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25100897936830131506501887017488256025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25100897936830131506501887017488256025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401614366989282104104030192279812096400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382294986995693032562203224330458383646839241 : Int) * 1 * (401614366989282104104030192279812096400000000 : Int) = (382294986995693032562203224330458383646839241 : Int) * 25100897936830131506501887017488256025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082F01LogArgument / pow2z (4 : Int)) = N3.frac (382294986995693032562203224330458383646839241) (401614366989282104104030192279812096400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (401614366989282104104030192279812096400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401614366989282104104030192279812096399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382294986995693032562203224330458383646839241 : Int) * 3 ≤ (4 : Int) * 401614366989282104104030192279812096400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459572506970049318729511096127873234659482277 rfl
  have hBridge42 : (q11EdgeS001G018082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (401614366989282104104030192279812096400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401614366989282104104030192279812096399999999 rfl
  have hInt45 : (2 : Int) * 401614366989282104104030192279812096400000000 ≤ (382294986995693032562203224330458383646839241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343656227008514889478549288431750958140517723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G018082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G018082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382294986995693032562203224330458383646839241 : Int) - (Nat.log2 25100897936830131506501887017488256025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G018082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G018082F01LogDown_exact : rdn (q11EdgeS001G018082F01LogArgument / pow2z q11EdgeS001G018082F01LogK) = q11EdgeS001G018082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G018082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G018082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F01LogArgument = N3.frac (382294986995693032562203224330458383646839241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401614366989282104104030192279812096400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382294986995693032562203224330458383646839241 : Int) * 1 * (401614366989282104104030192279812096400000000 : Int) = (382294986995693032562203224330458383646839241 : Int) * 25100897936830131506501887017488256025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F01LogArgument / pow2z q11EdgeS001G018082F01LogK) = N3.frac (382294986995693032562203224330458383646839241) (401614366989282104104030192279812096400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401614366989282104104030192279812096400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046620385105 : Int) * 401614366989282104104030192279812096400000000 ≤ (382294986995693032562203224330458383646839241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215962928845058330053850888556728867302358016 rfl
  have hInt18 : (382294986995693032562203224330458383646839241 : Int) * 1099511627776 < ((1046620385105 : Int)+1) * 401614366989282104104030192279812096400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185651438144223774050179303723083229097641983 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082F01LogArgument / pow2z q11EdgeS001G018082F01LogK)) = N3.frac (1046620385105) 1099511627776 := root129_rdn_cert (1046620385105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082F01LogDown = N3.frac (1046620385105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046620385105 : Int) * 1099511627776 = (1046620385105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082F01LogArgument / pow2z q11EdgeS001G018082F01LogK)) = q11EdgeS001G018082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082F01LogUp_exact : rup (q11EdgeS001G018082F01LogArgument / pow2z q11EdgeS001G018082F01LogK) = q11EdgeS001G018082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G018082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G018082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F01LogArgument = N3.frac (382294986995693032562203224330458383646839241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401614366989282104104030192279812096400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382294986995693032562203224330458383646839241 : Int) * 1 * (401614366989282104104030192279812096400000000 : Int) = (382294986995693032562203224330458383646839241 : Int) * 25100897936830131506501887017488256025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F01LogArgument / pow2z q11EdgeS001G018082F01LogK) = N3.frac (382294986995693032562203224330458383646839241) (401614366989282104104030192279812096400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401614366989282104104030192279812096400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046620385106 : Int)-1) * 401614366989282104104030192279812096400000000 < (382294986995693032562203224330458383646839241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215962928845058330053850888556728867302358015 rfl
  have hInt18 : (382294986995693032562203224330458383646839241 : Int) * 1099511627776 ≤ (1046620385106 : Int) * 401614366989282104104030192279812096400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185651438144223774050179303723083229097641984 rfl
  have hBridge19 : (rup (q11EdgeS001G018082F01LogArgument / pow2z q11EdgeS001G018082F01LogK)) = N3.frac (1046620385106) 1099511627776 := root129_rup_cert (1046620385106 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082F01LogUp = N3.frac (523310192553) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046620385106 : Int) * 549755813888 = (523310192553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082F01LogArgument / pow2z q11EdgeS001G018082F01LogK)) = q11EdgeS001G018082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082F01LogY_exact : logCoordinate q11EdgeS001G018082F01LogDown = q11EdgeS001G018082F01LogY := by
  have hBridge1 : q11EdgeS001G018082F01LogDown = N3.frac (1046620385105) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1046620385105 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-52891242671 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082F01LogDown - (1 : Rat)) = N3.frac (-52891242671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1046620385105 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2146132012881 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082F01LogDown + (1 : Rat)) = N3.frac (2146132012881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52891242671 : Int) * 1099511627776 * (2146132012881 : Int) = (-52891242671 : Int) * 1099511627776 * (2146132012881 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082F01LogDown - (1 : Rat)) / (q11EdgeS001G018082F01LogDown + (1 : Rat))) = N3.frac (-52891242671) (2146132012881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082F01LogDown = ((q11EdgeS001G018082F01LogDown - (1 : Rat)) / (q11EdgeS001G018082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082F01LogDown = N3.frac (-52891242671) (2146132012881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt23 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52891242671 : Int) * 2146132012881 = (-52891242671 : Int) * 2146132012881 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082F01LogDown = q11EdgeS001G018082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082F01LogH0 : Rat := ((88689150905709673685525666124999347368114685449152730344148173343892612278426680925562039466099576137194243694048860621672748 : Rat) / 88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265)
def q11EdgeS001G018082F01LogH1 : Rat := ((6419581758907688946002154263804015394981209930071259689330814197986090150039668215375099218914069363 : Rat) / 19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865)
def q11EdgeS001G018082F01LogH2 : Rat := ((836325374301011222479169242744775973218557828253294224192131623505880616288 : Rat) / 4179812656847338507619461616236150218391167735880721742704640827782750701465)
def q11EdgeS001G018082F01LogH3 : Rat := ((25940665951523611998033030035299620370477655267839 : Rat) / 181498878919784009179421499328450689348086035386213)
def q11EdgeS001G018082F01LogH4 : Rat := ((625801063404947206790740 : Rat) / 5629412087093242249902419)
def q11EdgeS001G018082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082F01LogP1 : Rat := ((2797483551282611214241 : Rat) / 4605882616712652749920161)
def q11EdgeS001G018082F01LogP2 : Rat := ((7825914219696770047414537997996772401206081 : Rat) / 21214154678935793280711603817611119534191874265921)
def q11EdgeS001G018082F01LogP3 : Rat := ((21892866303350405535646072349586023469754685232577398764282999521 : Rat) / 97709906263963757320974427392533381728624700319289599180108486883233133281)
def q11EdgeS001G018082F01LogP4 : Rat := ((61244933374052105204354962710651526831277719869787977909426867623725650507383431378561 : Rat) / 450040358741813410492173783656740167043779503435937288069905476182857806620903282935550722621978241)
def q11EdgeS001G018082F01LogP5 : Rat := ((171331693713310199513054512242471050256366078390525717609063662863034176410710229721610880827771224745287201 : Rat) / 2072833065148044518933984328968063306136476399178534180108008670909565341414668068524574269356049517786907025745396629216801)
def q11EdgeS001G018082F01LogP6 : Rat := ((479297594976375650896583909392515189321547180655114401007976509414983031568587234942549965477135763645319082587356072816886229441 : Rat) / 9547225782112583900155311436862804275070307372922457835407340124908584600079827941814736698105950600122793795184882344975850258655012857372709824961)
theorem q11EdgeS001G018082F01LogH6_exact : hsum (q11EdgeS001G018082F01LogY ^ 2) 6 0 = q11EdgeS001G018082F01LogH6 := by
  have hBridge1 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt2 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge6 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge8 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082F01LogH5_exact : hsum (q11EdgeS001G018082F01LogY ^ 2) 5 1 = q11EdgeS001G018082F01LogH5 := by
  have hBridge1 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt2 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge6 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge8 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2797483551282611214241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4605882616712652749920161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH6)) = q11EdgeS001G018082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F01LogY ^ 2) 5 0 q11EdgeS001G018082F01LogH6 q11EdgeS001G018082F01LogH5 q11EdgeS001G018082F01LogH6_exact hBridge32
theorem q11EdgeS001G018082F01LogH4_exact : hsum (q11EdgeS001G018082F01LogY ^ 2) 4 2 = q11EdgeS001G018082F01LogH4 := by
  have hBridge1 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt2 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge6 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge8 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F01LogH4 = N3.frac (625801063404947206790740) (5629412087093242249902419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50664708783839180249121771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2797483551282611214241 : Int) * (1 : Int) * (50664708783839180249121771 : Int) = (2797483551282611214241 : Int) * 4605882616712652749920161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH5) = N3.frac (2797483551282611214241) (50664708783839180249121771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50664708783839180249121771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5629412087093242249902419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50664708783839180249121771 + (2797483551282611214241 : Int) * 9) * (5629412087093242249902419 : Int) = (625801063404947206790740 : Int) * 9 * 50664708783839180249121771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH5)) = N3.frac (625801063404947206790740) (5629412087093242249902419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5629412087093242249902419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5629412087093242249902419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (625801063404947206790740 : Int) * 5629412087093242249902419 = (625801063404947206790740 : Int) * 5629412087093242249902419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH5)) = q11EdgeS001G018082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F01LogY ^ 2) 4 1 q11EdgeS001G018082F01LogH5 q11EdgeS001G018082F01LogH4 q11EdgeS001G018082F01LogH5_exact hBridge32
theorem q11EdgeS001G018082F01LogH3_exact : hsum (q11EdgeS001G018082F01LogY ^ 2) 3 3 = q11EdgeS001G018082F01LogH3 := by
  have hBridge1 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt2 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge6 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge8 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F01LogH3 = N3.frac (25940665951523611998033030035299620370477655267839) (181498878919784009179421499328450689348086035386213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F01LogH4 = N3.frac (625801063404947206790740) (5629412087093242249902419) := rfl
  have hInt19 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5629412087093242249902419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25928411274254858454203071332635812764012290769459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2797483551282611214241 : Int) * (625801063404947206790740 : Int) * (25928411274254858454203071332635812764012290769459 : Int) = (1750668181250506261422671809115372352194928340 : Int) * 4605882616712652749920161 * 5629412087093242249902419 := rfl
  have hBridge23 : ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH4) = N3.frac (1750668181250506261422671809115372352194928340) (25928411274254858454203071332635812764012290769459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25928411274254858454203071332635812764012290769459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181498878919784009179421499328450689348086035386213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25928411274254858454203071332635812764012290769459 + (1750668181250506261422671809115372352194928340 : Int) * 7) * (181498878919784009179421499328450689348086035386213 : Int) = (25940665951523611998033030035299620370477655267839 : Int) * 7 * 25928411274254858454203071332635812764012290769459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH4)) = N3.frac (25940665951523611998033030035299620370477655267839) (181498878919784009179421499328450689348086035386213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181498878919784009179421499328450689348086035386213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181498878919784009179421499328450689348086035386213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25940665951523611998033030035299620370477655267839 : Int) * 181498878919784009179421499328450689348086035386213 = (25940665951523611998033030035299620370477655267839 : Int) * 181498878919784009179421499328450689348086035386213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH4)) = q11EdgeS001G018082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F01LogY ^ 2) 3 2 q11EdgeS001G018082F01LogH4 q11EdgeS001G018082F01LogH3 q11EdgeS001G018082F01LogH4_exact hBridge32
theorem q11EdgeS001G018082F01LogH2_exact : hsum (q11EdgeS001G018082F01LogY ^ 2) 2 4 = q11EdgeS001G018082F01LogH2 := by
  have hBridge1 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt2 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge6 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge8 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F01LogH2 = N3.frac (836325374301011222479169242744775973218557828253294224192131623505880616288) (4179812656847338507619461616236150218391167735880721742704640827782750701465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F01LogH3 = N3.frac (25940665951523611998033030035299620370477655267839) (181498878919784009179421499328450689348086035386213) := rfl
  have hInt19 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181498878919784009179421499328450689348086035386213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (835962531369467701523892323247230043678233547176144348540928165556550140293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2797483551282611214241 : Int) * (25940665951523611998033030035299620370477655267839 : Int) * (835962531369467701523892323247230043678233547176144348540928165556550140293 : Int) = (72568586308704191055383899509185908064856215429975130240691589866095199 : Int) * 4605882616712652749920161 * 181498878919784009179421499328450689348086035386213 := rfl
  have hBridge23 : ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH3) = N3.frac (72568586308704191055383899509185908064856215429975130240691589866095199) (835962531369467701523892323247230043678233547176144348540928165556550140293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (835962531369467701523892323247230043678233547176144348540928165556550140293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4179812656847338507619461616236150218391167735880721742704640827782750701465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 835962531369467701523892323247230043678233547176144348540928165556550140293 + (72568586308704191055383899509185908064856215429975130240691589866095199 : Int) * 5) * (4179812656847338507619461616236150218391167735880721742704640827782750701465 : Int) = (836325374301011222479169242744775973218557828253294224192131623505880616288 : Int) * 5 * 835962531369467701523892323247230043678233547176144348540928165556550140293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH3)) = N3.frac (836325374301011222479169242744775973218557828253294224192131623505880616288) (4179812656847338507619461616236150218391167735880721742704640827782750701465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4179812656847338507619461616236150218391167735880721742704640827782750701465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4179812656847338507619461616236150218391167735880721742704640827782750701465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (836325374301011222479169242744775973218557828253294224192131623505880616288 : Int) * 4179812656847338507619461616236150218391167735880721742704640827782750701465 = (836325374301011222479169242744775973218557828253294224192131623505880616288 : Int) * 4179812656847338507619461616236150218391167735880721742704640827782750701465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH3)) = q11EdgeS001G018082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F01LogY ^ 2) 2 3 q11EdgeS001G018082F01LogH3 q11EdgeS001G018082F01LogH2 q11EdgeS001G018082F01LogH3_exact hBridge32
theorem q11EdgeS001G018082F01LogH1_exact : hsum (q11EdgeS001G018082F01LogY ^ 2) 1 5 = q11EdgeS001G018082F01LogH1 := by
  have hBridge1 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt2 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge6 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge8 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F01LogH1 = N3.frac (6419581758907688946002154263804015394981209930071259689330814197986090150039668215375099218914069363) (19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F01LogH2 = N3.frac (836325374301011222479169242744775973218557828253294224192131623505880616288) (4179812656847338507619461616236150218391167735880721742704640827782750701465) := rfl
  have hInt19 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4179812656847338507619461616236150218391167735880721742704640827782750701465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2797483551282611214241 : Int) * (836325374301011222479169242744775973218557828253294224192131623505880616288 : Int) * (19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 : Int) = (2339606478127351947083644994942642690279973669931692778458333897191796371232514257061137082157408 : Int) * 4605882616712652749920161 * 4179812656847338507619461616236150218391167735880721742704640827782750701465 := rfl
  have hBridge23 : ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH2) = N3.frac (2339606478127351947083644994942642690279973669931692778458333897191796371232514257061137082157408) (19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 + (2339606478127351947083644994942642690279973669931692778458333897191796371232514257061137082157408 : Int) * 3) * (19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 : Int) = (6419581758907688946002154263804015394981209930071259689330814197986090150039668215375099218914069363 : Int) * 3 * 19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH2)) = N3.frac (6419581758907688946002154263804015394981209930071259689330814197986090150039668215375099218914069363) (19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6419581758907688946002154263804015394981209930071259689330814197986090150039668215375099218914069363 : Int) * 19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 = (6419581758907688946002154263804015394981209930071259689330814197986090150039668215375099218914069363 : Int) * 19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH2)) = q11EdgeS001G018082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F01LogY ^ 2) 1 4 q11EdgeS001G018082F01LogH2 q11EdgeS001G018082F01LogH1 q11EdgeS001G018082F01LogH2_exact hBridge32
theorem q11EdgeS001G018082F01LogH0_exact : hsum (q11EdgeS001G018082F01LogY ^ 2) 0 6 = q11EdgeS001G018082F01LogH0 := by
  have hBridge1 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt2 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge6 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge8 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F01LogH0 = N3.frac (88689150905709673685525666124999347368114685449152730344148173343892612278426680925562039466099576137194243694048860621672748) (88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F01LogH1 = N3.frac (6419581758907688946002154263804015394981209930071259689330814197986090150039668215375099218914069363) (19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865) := rfl
  have hInt19 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2797483551282611214241 : Int) * (6419581758907688946002154263804015394981209930071259689330814197986090150039668215375099218914069363 : Int) * (88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 : Int) = (17958674376658153349669830254417050054306150959879306194469088316761562354769105344140165868568987420998703829115927398483 : Int) * 4605882616712652749920161 * 19251726457288684782165211856427218256872789869203983989657067592266695061005307103354114245495735865 := rfl
  have hBridge23 : ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH1) = N3.frac (17958674376658153349669830254417050054306150959879306194469088316761562354769105344140165868568987420998703829115927398483) (88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 + (17958674376658153349669830254417050054306150959879306194469088316761562354769105344140165868568987420998703829115927398483 : Int) * 1) * (88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 : Int) = (88689150905709673685525666124999347368114685449152730344148173343892612278426680925562039466099576137194243694048860621672748 : Int) * 1 * 88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH1)) = N3.frac (88689150905709673685525666124999347368114685449152730344148173343892612278426680925562039466099576137194243694048860621672748) (88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88689150905709673685525666124999347368114685449152730344148173343892612278426680925562039466099576137194243694048860621672748 : Int) * 88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 = (88689150905709673685525666124999347368114685449152730344148173343892612278426680925562039466099576137194243694048860621672748 : Int) * 88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082F01LogY ^ 2) * q11EdgeS001G018082F01LogH1)) = q11EdgeS001G018082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F01LogY ^ 2) 0 5 q11EdgeS001G018082F01LogH1 q11EdgeS001G018082F01LogH0 q11EdgeS001G018082F01LogH1_exact hBridge32
theorem q11EdgeS001G018082F01LogP0_exact : (q11EdgeS001G018082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082F01LogP0 := by
  have hBridge1 : q11EdgeS001G018082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082F01LogP1_exact : (q11EdgeS001G018082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082F01LogP1 := by
  have hBridge1 : q11EdgeS001G018082F01LogP1 = N3.frac (2797483551282611214241) (4605882616712652749920161) := rfl
  have hBridge2 : q11EdgeS001G018082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt4 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge8 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge10 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2797483551282611214241 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 1 * 4605882616712652749920161 := rfl
  have hBridge15 : (q11EdgeS001G018082F01LogP0 * (q11EdgeS001G018082F01LogY ^ 2)) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2797483551282611214241 : Int) * 4605882616712652749920161 = (2797483551282611214241 : Int) * 4605882616712652749920161 := rfl
  have hBridge19 : (q11EdgeS001G018082F01LogP0 * (q11EdgeS001G018082F01LogY ^ 2)) = q11EdgeS001G018082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F01LogY ^ 2) 0 q11EdgeS001G018082F01LogP0 q11EdgeS001G018082F01LogP1 q11EdgeS001G018082F01LogP0_exact hBridge19
theorem q11EdgeS001G018082F01LogP2_exact : (q11EdgeS001G018082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082F01LogP2 := by
  have hBridge1 : q11EdgeS001G018082F01LogP2 = N3.frac (7825914219696770047414537997996772401206081) (21214154678935793280711603817611119534191874265921) := rfl
  have hBridge2 : q11EdgeS001G018082F01LogP1 = N3.frac (2797483551282611214241) (4605882616712652749920161) := rfl
  have hBridge3 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt4 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge8 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge10 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge9.trans hBridge8
  have hInt11 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21214154678935793280711603817611119534191874265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2797483551282611214241 : Int) * (2797483551282611214241 : Int) * (21214154678935793280711603817611119534191874265921 : Int) = (7825914219696770047414537997996772401206081 : Int) * 4605882616712652749920161 * 4605882616712652749920161 := rfl
  have hBridge15 : (q11EdgeS001G018082F01LogP1 * (q11EdgeS001G018082F01LogY ^ 2)) = N3.frac (7825914219696770047414537997996772401206081) (21214154678935793280711603817611119534191874265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21214154678935793280711603817611119534191874265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21214154678935793280711603817611119534191874265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7825914219696770047414537997996772401206081 : Int) * 21214154678935793280711603817611119534191874265921 = (7825914219696770047414537997996772401206081 : Int) * 21214154678935793280711603817611119534191874265921 := rfl
  have hBridge19 : (q11EdgeS001G018082F01LogP1 * (q11EdgeS001G018082F01LogY ^ 2)) = q11EdgeS001G018082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F01LogY ^ 2) 1 q11EdgeS001G018082F01LogP1 q11EdgeS001G018082F01LogP2 q11EdgeS001G018082F01LogP1_exact hBridge19
theorem q11EdgeS001G018082F01LogP3_exact : (q11EdgeS001G018082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082F01LogP3 := by
  have hBridge1 : q11EdgeS001G018082F01LogP3 = N3.frac (21892866303350405535646072349586023469754685232577398764282999521) (97709906263963757320974427392533381728624700319289599180108486883233133281) := rfl
  have hBridge2 : q11EdgeS001G018082F01LogP2 = N3.frac (7825914219696770047414537997996772401206081) (21214154678935793280711603817611119534191874265921) := rfl
  have hBridge3 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt4 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge8 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge10 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge9.trans hBridge8
  have hInt11 : (21214154678935793280711603817611119534191874265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97709906263963757320974427392533381728624700319289599180108486883233133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7825914219696770047414537997996772401206081 : Int) * (2797483551282611214241 : Int) * (97709906263963757320974427392533381728624700319289599180108486883233133281 : Int) = (21892866303350405535646072349586023469754685232577398764282999521 : Int) * 21214154678935793280711603817611119534191874265921 * 4605882616712652749920161 := rfl
  have hBridge15 : (q11EdgeS001G018082F01LogP2 * (q11EdgeS001G018082F01LogY ^ 2)) = N3.frac (21892866303350405535646072349586023469754685232577398764282999521) (97709906263963757320974427392533381728624700319289599180108486883233133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97709906263963757320974427392533381728624700319289599180108486883233133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97709906263963757320974427392533381728624700319289599180108486883233133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21892866303350405535646072349586023469754685232577398764282999521 : Int) * 97709906263963757320974427392533381728624700319289599180108486883233133281 = (21892866303350405535646072349586023469754685232577398764282999521 : Int) * 97709906263963757320974427392533381728624700319289599180108486883233133281 := rfl
  have hBridge19 : (q11EdgeS001G018082F01LogP2 * (q11EdgeS001G018082F01LogY ^ 2)) = q11EdgeS001G018082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F01LogY ^ 2) 2 q11EdgeS001G018082F01LogP2 q11EdgeS001G018082F01LogP3 q11EdgeS001G018082F01LogP2_exact hBridge19
theorem q11EdgeS001G018082F01LogP4_exact : (q11EdgeS001G018082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082F01LogP4 := by
  have hBridge1 : q11EdgeS001G018082F01LogP4 = N3.frac (61244933374052105204354962710651526831277719869787977909426867623725650507383431378561) (450040358741813410492173783656740167043779503435937288069905476182857806620903282935550722621978241) := rfl
  have hBridge2 : q11EdgeS001G018082F01LogP3 = N3.frac (21892866303350405535646072349586023469754685232577398764282999521) (97709906263963757320974427392533381728624700319289599180108486883233133281) := rfl
  have hBridge3 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt4 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge8 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge10 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge9.trans hBridge8
  have hInt11 : (97709906263963757320974427392533381728624700319289599180108486883233133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (450040358741813410492173783656740167043779503435937288069905476182857806620903282935550722621978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21892866303350405535646072349586023469754685232577398764282999521 : Int) * (2797483551282611214241 : Int) * (450040358741813410492173783656740167043779503435937288069905476182857806620903282935550722621978241 : Int) = (61244933374052105204354962710651526831277719869787977909426867623725650507383431378561 : Int) * 97709906263963757320974427392533381728624700319289599180108486883233133281 * 4605882616712652749920161 := rfl
  have hBridge15 : (q11EdgeS001G018082F01LogP3 * (q11EdgeS001G018082F01LogY ^ 2)) = N3.frac (61244933374052105204354962710651526831277719869787977909426867623725650507383431378561) (450040358741813410492173783656740167043779503435937288069905476182857806620903282935550722621978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (450040358741813410492173783656740167043779503435937288069905476182857806620903282935550722621978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (450040358741813410492173783656740167043779503435937288069905476182857806620903282935550722621978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61244933374052105204354962710651526831277719869787977909426867623725650507383431378561 : Int) * 450040358741813410492173783656740167043779503435937288069905476182857806620903282935550722621978241 = (61244933374052105204354962710651526831277719869787977909426867623725650507383431378561 : Int) * 450040358741813410492173783656740167043779503435937288069905476182857806620903282935550722621978241 := rfl
  have hBridge19 : (q11EdgeS001G018082F01LogP3 * (q11EdgeS001G018082F01LogY ^ 2)) = q11EdgeS001G018082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F01LogY ^ 2) 3 q11EdgeS001G018082F01LogP3 q11EdgeS001G018082F01LogP4 q11EdgeS001G018082F01LogP3_exact hBridge19
theorem q11EdgeS001G018082F01LogP5_exact : (q11EdgeS001G018082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082F01LogP5 := by
  have hBridge1 : q11EdgeS001G018082F01LogP5 = N3.frac (171331693713310199513054512242471050256366078390525717609063662863034176410710229721610880827771224745287201) (2072833065148044518933984328968063306136476399178534180108008670909565341414668068524574269356049517786907025745396629216801) := rfl
  have hBridge2 : q11EdgeS001G018082F01LogP4 = N3.frac (61244933374052105204354962710651526831277719869787977909426867623725650507383431378561) (450040358741813410492173783656740167043779503435937288069905476182857806620903282935550722621978241) := rfl
  have hBridge3 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt4 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge8 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge10 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge9.trans hBridge8
  have hInt11 : (450040358741813410492173783656740167043779503435937288069905476182857806620903282935550722621978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2072833065148044518933984328968063306136476399178534180108008670909565341414668068524574269356049517786907025745396629216801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61244933374052105204354962710651526831277719869787977909426867623725650507383431378561 : Int) * (2797483551282611214241 : Int) * (2072833065148044518933984328968063306136476399178534180108008670909565341414668068524574269356049517786907025745396629216801 : Int) = (171331693713310199513054512242471050256366078390525717609063662863034176410710229721610880827771224745287201 : Int) * 450040358741813410492173783656740167043779503435937288069905476182857806620903282935550722621978241 * 4605882616712652749920161 := rfl
  have hBridge15 : (q11EdgeS001G018082F01LogP4 * (q11EdgeS001G018082F01LogY ^ 2)) = N3.frac (171331693713310199513054512242471050256366078390525717609063662863034176410710229721610880827771224745287201) (2072833065148044518933984328968063306136476399178534180108008670909565341414668068524574269356049517786907025745396629216801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2072833065148044518933984328968063306136476399178534180108008670909565341414668068524574269356049517786907025745396629216801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2072833065148044518933984328968063306136476399178534180108008670909565341414668068524574269356049517786907025745396629216801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171331693713310199513054512242471050256366078390525717609063662863034176410710229721610880827771224745287201 : Int) * 2072833065148044518933984328968063306136476399178534180108008670909565341414668068524574269356049517786907025745396629216801 = (171331693713310199513054512242471050256366078390525717609063662863034176410710229721610880827771224745287201 : Int) * 2072833065148044518933984328968063306136476399178534180108008670909565341414668068524574269356049517786907025745396629216801 := rfl
  have hBridge19 : (q11EdgeS001G018082F01LogP4 * (q11EdgeS001G018082F01LogY ^ 2)) = q11EdgeS001G018082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F01LogY ^ 2) 4 q11EdgeS001G018082F01LogP4 q11EdgeS001G018082F01LogP5 q11EdgeS001G018082F01LogP4_exact hBridge19
theorem q11EdgeS001G018082F01LogP6_exact : (q11EdgeS001G018082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082F01LogP6 := by
  have hBridge1 : q11EdgeS001G018082F01LogP6 = N3.frac (479297594976375650896583909392515189321547180655114401007976509414983031568587234942549965477135763645319082587356072816886229441) (9547225782112583900155311436862804275070307372922457835407340124908584600079827941814736698105950600122793795184882344975850258655012857372709824961) := rfl
  have hBridge2 : q11EdgeS001G018082F01LogP5 = N3.frac (171331693713310199513054512242471050256366078390525717609063662863034176410710229721610880827771224745287201) (2072833065148044518933984328968063306136476399178534180108008670909565341414668068524574269356049517786907025745396629216801) := rfl
  have hBridge3 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hInt4 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge8 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge10 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge9.trans hBridge8
  have hInt11 : (2072833065148044518933984328968063306136476399178534180108008670909565341414668068524574269356049517786907025745396629216801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9547225782112583900155311436862804275070307372922457835407340124908584600079827941814736698105950600122793795184882344975850258655012857372709824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171331693713310199513054512242471050256366078390525717609063662863034176410710229721610880827771224745287201 : Int) * (2797483551282611214241 : Int) * (9547225782112583900155311436862804275070307372922457835407340124908584600079827941814736698105950600122793795184882344975850258655012857372709824961 : Int) = (479297594976375650896583909392515189321547180655114401007976509414983031568587234942549965477135763645319082587356072816886229441 : Int) * 2072833065148044518933984328968063306136476399178534180108008670909565341414668068524574269356049517786907025745396629216801 * 4605882616712652749920161 := rfl
  have hBridge15 : (q11EdgeS001G018082F01LogP5 * (q11EdgeS001G018082F01LogY ^ 2)) = N3.frac (479297594976375650896583909392515189321547180655114401007976509414983031568587234942549965477135763645319082587356072816886229441) (9547225782112583900155311436862804275070307372922457835407340124908584600079827941814736698105950600122793795184882344975850258655012857372709824961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9547225782112583900155311436862804275070307372922457835407340124908584600079827941814736698105950600122793795184882344975850258655012857372709824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9547225782112583900155311436862804275070307372922457835407340124908584600079827941814736698105950600122793795184882344975850258655012857372709824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (479297594976375650896583909392515189321547180655114401007976509414983031568587234942549965477135763645319082587356072816886229441 : Int) * 9547225782112583900155311436862804275070307372922457835407340124908584600079827941814736698105950600122793795184882344975850258655012857372709824961 = (479297594976375650896583909392515189321547180655114401007976509414983031568587234942549965477135763645319082587356072816886229441 : Int) * 9547225782112583900155311436862804275070307372922457835407340124908584600079827941814736698105950600122793795184882344975850258655012857372709824961 := rfl
  have hBridge19 : (q11EdgeS001G018082F01LogP5 * (q11EdgeS001G018082F01LogY ^ 2)) = q11EdgeS001G018082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F01LogY ^ 2) 5 q11EdgeS001G018082F01LogP5 q11EdgeS001G018082F01LogP6 q11EdgeS001G018082F01LogP5_exact hBridge19
def q11EdgeS001G018082F01LogPositive : QI := ⟨((2994287820131 : Rat) / 1099511627776), ((2994287820133 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082F01LogPositive_exact : logPos q11EdgeS001G018082F01LogArgument q11EdgeS001G018082F01LogK = q11EdgeS001G018082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082F01LogArgument q11EdgeS001G018082F01LogK q11EdgeS001G018082F01LogDown q11EdgeS001G018082F01LogUp q11EdgeS001G018082F01LogY q11EdgeS001G018082F01LogH0 q11EdgeS001G018082F01LogP6 q11EdgeS001G018082F01LogPositive
    q11EdgeS001G018082F01LogDown_exact q11EdgeS001G018082F01LogUp_exact q11EdgeS001G018082F01LogY_exact q11EdgeS001G018082F01LogH0_exact q11EdgeS001G018082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F01LogDown = N3.frac (1046620385105) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082F01LogUp = N3.frac (523310192553) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G018082F01LogY = N3.frac (-52891242671) (2146132012881) := rfl
  have hBridge7 : q11EdgeS001G018082F01LogH0 = N3.frac (88689150905709673685525666124999347368114685449152730344148173343892612278426680925562039466099576137194243694048860621672748) (88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265) := rfl
  have hBridge8 : q11EdgeS001G018082F01LogP6 = N3.frac (479297594976375650896583909392515189321547180655114401007976509414983031568587234942549965477135763645319082587356072816886229441) (9547225782112583900155311436862804275070307372922457835407340124908584600079827941814736698105950600122793795184882344975850258655012857372709824961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1046620385105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046620385104 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2146132012881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2146132012880 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52891242671 : Int) * 1 < (0 : Int) * 2146132012881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52891242670 rfl
  have hBridge16 : q11EdgeS001G018082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G018082F01LogY) = N3.frac (52891242671) (2146132012881) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52891242671) (2146132012881))
  have hInt18 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52891242671 : Int) * (88689150905709673685525666124999347368114685449152730344148173343892612278426680925562039466099576137194243694048860621672748 : Int) * (190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465 : Int) = (-4690879402838829790373360947216264701363578995849969691974566381113197691782379798914988716467151959322581532286249765671949236415429908 : Int) * 2146132012881 * 88671192231333015532175996294744930318060379298192851037953704255575850716071911820217899300231007149773244990219744694274265 := rfl
  have hBridge22 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogH0) = N3.frac (-4690879402838829790373360947216264701363578995849969691974566381113197691782379798914988716467151959322581532286249765671949236415429908) (190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4690879402838829790373360947216264701363578995849969691974566381113197691782379798914988716467151959322581532286249765671949236415429908 : Int) * (190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465 : Int) = (-9381758805677659580746721894432529402727157991699939383949132762226395383564759597829977432934303918645163064572499531343898472830859816 : Int) * 1 * 190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogH0)) = N3.frac (-9381758805677659580746721894432529402727157991699939383949132762226395383564759597829977432934303918645163064572499531343898472830859816) (190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9547225782112583900155311436862804275070307372922457835407340124908584600079827941814736698105950600122793795184882344975850258655012857372709824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20489606885194659210200312062517810482694970770045449549832605054832258633885999534051008217895143381645481373429428792564180952941727235354229097881076107322641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52891242671 : Int) * (479297594976375650896583909392515189321547180655114401007976509414983031568587234942549965477135763645319082587356072816886229441 : Int) * (20489606885194659210200312062517810482694970770045449549832605054832258633885999534051008217895143381645481373429428792564180952941727235354229097881076107322641 : Int) = (25350645407522155063626798276593397069459459781205532540979692566135383766041401223979300967593859976977471170354940603643476107962115676911 : Int) * 2146132012881 * 9547225782112583900155311436862804275070307372922457835407340124908584600079827941814736698105950600122793795184882344975850258655012857372709824961 := rfl
  have hBridge32 : ((-q11EdgeS001G018082F01LogY) * q11EdgeS001G018082F01LogP6) = N3.frac (25350645407522155063626798276593397069459459781205532540979692566135383766041401223979300967593859976977471170354940603643476107962115676911) (20489606885194659210200312062517810482694970770045449549832605054832258633885999534051008217895143381645481373429428792564180952941727235354229097881076107322641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2146132012881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52891242671 : Int) * (-52891242671 : Int) * (4605882616712652749920161 : Int) = (2797483551282611214241 : Int) * 2146132012881 * 2146132012881 := rfl
  have hBridge37 : (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) = N3.frac (2797483551282611214241) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G018082F01LogY ^ 2) = (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogY) := pow_two q11EdgeS001G018082F01LogY
  have hBridge39 : (q11EdgeS001G018082F01LogY ^ 2) = N3.frac (2797483551282611214241) (4605882616712652749920161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4605882616712652749920161 - (2797483551282611214241 : Int) * 1) * (4605882616712652749920161 : Int) = (4603085133161370138705920 : Int) * 1 * 4605882616712652749920161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G018082F01LogY ^ 2)) = N3.frac (4603085133161370138705920) (4605882616712652749920161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20489606885194659210200312062517810482694970770045449549832605054832258633885999534051008217895143381645481373429428792564180952941727235354229097881076107322641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4605882616712652749920161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20477162074285759101891892341268912315820872770359076945554217567814783742574157740224134568800607445222342385287175878716505728129123783409768790957655347691520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4603085133161370138705920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25350645407522155063626798276593397069459459781205532540979692566135383766041401223979300967593859976977471170354940603643476107962115676911 : Int) * 4605882616712652749920161 * (20477162074285759101891892341268912315820872770359076945554217567814783742574157740224134568800607445222342385287175878716505728129123783409768790957655347691520 : Int) = (25350645407522155063626798276593397069459459781205532540979692566135383766041401223979300967593859976977471170354940603643476107962115676911 : Int) * 20489606885194659210200312062517810482694970770045449549832605054832258633885999534051008217895143381645481373429428792564180952941727235354229097881076107322641 * (4603085133161370138705920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G018082F01LogY) * q11EdgeS001G018082F01LogP6) / ((1 : Rat) - (q11EdgeS001G018082F01LogY ^ 2))) = N3.frac (25350645407522155063626798276593397069459459781205532540979692566135383766041401223979300967593859976977471170354940603643476107962115676911) (20477162074285759101891892341268912315820872770359076945554217567814783742574157740224134568800607445222342385287175878716505728129123783409768790957655347691520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20477162074285759101891892341268912315820872770359076945554217567814783742574157740224134568800607445222342385287175878716505728129123783409768790957655347691520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10238581037142879550945946170634456157910436385179538472777108783907391871287078870112067284400303722611171192643587939358252864064561891704884395478827673845760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25350645407522155063626798276593397069459459781205532540979692566135383766041401223979300967593859976977471170354940603643476107962115676911 : Int) * (10238581037142879550945946170634456157910436385179538472777108783907391871287078870112067284400303722611171192643587939358252864064561891704884395478827673845760 : Int) = (25350645407522155063626798276593397069459459781205532540979692566135383766041401223979300967593859976977471170354940603643476107962115676911 : Int) * 1 * 20477162074285759101891892341268912315820872770359076945554217567814783742574157740224134568800607445222342385287175878716505728129123783409768790957655347691520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G018082F01LogY) * q11EdgeS001G018082F01LogP6) / ((1 : Rat) - (q11EdgeS001G018082F01LogY ^ 2)))) = N3.frac (25350645407522155063626798276593397069459459781205532540979692566135383766041401223979300967593859976977471170354940603643476107962115676911) (10238581037142879550945946170634456157910436385179538472777108783907391871287078870112067284400303722611171192643587939358252864064561891704884395478827673845760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G018082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G018082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G018082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G018082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((523310192553 : Int) * 1099511627776 - (1046620385105 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G018082F01LogUp - q11EdgeS001G018082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046620385105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1046620385105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1046620385105 : Int) = (1 : Int) * 1099511627776 * (1046620385105 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G018082F01LogUp - q11EdgeS001G018082F01LogDown) / q11EdgeS001G018082F01LogDown) = N3.frac (1) (1046620385105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10238581037142879550945946170634456157910436385179538472777108783907391871287078870112067284400303722611171192643587939358252864064561891704884395478827673845760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (157674147972000345084567571027770624831820720331764892480767475272173834817821014599725836179764677328212036366711254266117094106594253132255219690373946177224704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9381758805677659580746721894432529402727157991699939383949132762226395383564759597829977432934303918645163064572499531343898472830859816 : Int) * 10238581037142879550945946170634456157910436385179538472777108783907391871287078870112067284400303722611171192643587939358252864064561891704884395478827673845760 - (25350645407522155063626798276593397069459459781205532540979692566135383766041401223979300967593859976977471170354940603643476107962115676911 : Int) * 190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465) * (157674147972000345084567571027770624831820720331764892480767475272173834817821014599725836179764677328212036366711254266117094106594253132255219690373946177224704 : Int) = (-7773306206637709175097028937120373008880754234510532461555497352565582218551977159830593722117652336654869490575620951075855959488075865384016510741936911900359 : Int) * 190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465 * 10238581037142879550945946170634456157910436385179538472777108783907391871287078870112067284400303722611171192643587939358252864064561891704884395478827673845760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082F01LogY) * q11EdgeS001G018082F01LogP6) / ((1 : Rat) - (q11EdgeS001G018082F01LogY ^ 2))))) = N3.frac (-7773306206637709175097028937120373008880754234510532461555497352565582218551977159830593722117652336654869490575620951075855959488075865384016510741936911900359) (157674147972000345084567571027770624831820720331764892480767475272173834817821014599725836179764677328212036366711254266117094106594253132255219690373946177224704) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G018082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (157674147972000345084567571027770624831820720331764892480767475272173834817821014599725836179764677328212036366711254266117094106594253132255219690373946177224704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (75184892641067669431957040323148071685705528417475172272094476352774541291151530551779668893701876319986360724788310177858874371811987463119134755312893952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7773306206637709175097028937120373008880754234510532461555497352565582218551977159830593722117652336654869490575620951075855959488075865384016510741936911900359 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 157674147972000345084567571027770624831820720331764892480767475272173834817821014599725836179764677328212036366711254266117094106594253132255219690373946177224704) * (75184892641067669431957040323148071685705528417475172272094476352774541291151530551779668893701876319986360724788310177858874371811987463119134755312893952000000000000000000000 : Int) = (204750184178017102115372071120982705359618120624658858040428583138135359157615146545138129303712470650756407847961998172368734528819092779450787908920974965629089894439909362061 : Int) * 157674147972000345084567571027770624831820720331764892480767475272173834817821014599725836179764677328212036366711254266117094106594253132255219690373946177224704 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082F01LogY) * q11EdgeS001G018082F01LogP6) / ((1 : Rat) - (q11EdgeS001G018082F01LogY ^ 2))))) + ((q11EdgeS001G018082F01LogK : Rat) * L2.lo)) = N3.frac (204750184178017102115372071120982705359618120624658858040428583138135359157615146545138129303712470650756407847961998172368734528819092779450787908920974965629089894439909362061) (75184892641067669431957040323148071685705528417475172272094476352774541291151530551779668893701876319986360724788310177858874371811987463119134755312893952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10238581037142879550945946170634456157910436385179538472777108783907391871287078870112067284400303722611171192643587939358252864064561891704884395478827673845760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (788370739860001725422837855138853124159103601658824462403837376360869174089105072998629180898823386641060181833556271330585470532971265661276098451869730886123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9381758805677659580746721894432529402727157991699939383949132762226395383564759597829977432934303918645163064572499531343898472830859816 : Int) * 10238581037142879550945946170634456157910436385179538472777108783907391871287078870112067284400303722611171192643587939358252864064561891704884395478827673845760 + (25350645407522155063626798276593397069459459781205532540979692566135383766041401223979300967593859976977471170354940603643476107962115676911 : Int) * 190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465) * (788370739860001725422837855138853124159103601658824462403837376360869174089105072998629180898823386641060181833556271330585470532971265661276098451869730886123520 : Int) = (-38866531033188545871581145292843453164605244237957279159080729956522259081449013143968119510617885894781535103868650318924749237205718473958987233083518745257501 : Int) * 190300084267988814421900508349992535065969005370924965523807773441309176165057377332270176817230132722632756913579449839232748299926807465 * 10238581037142879550945946170634456157910436385179538472777108783907391871287078870112067284400303722611171192643587939358252864064561891704884395478827673845760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F01LogY) * q11EdgeS001G018082F01LogP6) / ((1 : Rat) - (q11EdgeS001G018082F01LogY ^ 2))))) = N3.frac (-38866531033188545871581145292843453164605244237957279159080729956522259081449013143968119510617885894781535103868650318924749237205718473958987233083518745257501) (788370739860001725422837855138853124159103601658824462403837376360869174089105072998629180898823386641060181833556271330585470532971265661276098451869730886123520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (788370739860001725422837855138853124159103601658824462403837376360869174089105072998629180898823386641060181833556271330585470532971265661276098451869730886123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046620385105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (788370739860001725422837855138853124159103601658824462403837376360869174089105072998629180898823386641060181833556271330585470532971265661276098451869730886123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38866531033188545871581145292843453164605244237957279159080729956522259081449013143968119510617885894781535103868650318924749237205718473958987233083518745257501 : Int) * 1046620385105 + (1 : Int) * 788370739860001725422837855138853124159103601658824462403837376360869174089105072998629180898823386641060181833556271330585470532971265661276098451869730886123520) * (788370739860001725422837855138853124159103601658824462403837376360869174089105072998629180898823386641060181833556271330585470532971265661276098451869730886123520 : Int) = (-38866531032435292112071282430126230000111324418225082732783392132701240245799579279419499509086935319288899752404199843951639506060544047834344198428514791925277 : Int) * 788370739860001725422837855138853124159103601658824462403837376360869174089105072998629180898823386641060181833556271330585470532971265661276098451869730886123520 * 1046620385105 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F01LogY) * q11EdgeS001G018082F01LogP6) / ((1 : Rat) - (q11EdgeS001G018082F01LogY ^ 2))))) + ((q11EdgeS001G018082F01LogUp - q11EdgeS001G018082F01LogDown) / q11EdgeS001G018082F01LogDown)) = N3.frac (-38866531032435292112071282430126230000111324418225082732783392132701240245799579279419499509086935319288899752404199843951639506060544047834344198428514791925277) (788370739860001725422837855138853124159103601658824462403837376360869174089105072998629180898823386641060181833556271330585470532971265661276098451869730886123520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G018082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (788370739860001725422837855138853124159103601658824462403837376360869174089105072998629180898823386641060181833556271330585470532971265661276098451869730886123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (75184892641067669431957040323148071685705528417475172272094476352774541291151530551779668893701876319986360724788310177858874371811987463119134755312893952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38866531032435292112071282430126230000111324418225082732783392132701240245799579279419499509086935319288899752404199843951639506060544047834344198428514791925277 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 788370739860001725422837855138853124159103601658824462403837376360869174089105072998629180898823386641060181833556271330585470532971265661276098451869730886123520) * (75184892641067669431957040323148071685705528417475172272094476352774541291151530551779668893701876319986360724788310177858874371811987463119134755312893952000000000000000000000 : Int) = (204750184178088937992463225716826558542027769345865808425677769562081927522385621553642705586009390154538676794044036904705911902582564417597005277753854492742205433400125781619 : Int) * 788370739860001725422837855138853124159103601658824462403837376360869174089105072998629180898823386641060181833556271330585470532971265661276098451869730886123520 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F01LogY) * q11EdgeS001G018082F01LogP6) / ((1 : Rat) - (q11EdgeS001G018082F01LogY ^ 2))))) + ((q11EdgeS001G018082F01LogUp - q11EdgeS001G018082F01LogDown) / q11EdgeS001G018082F01LogDown)) + ((q11EdgeS001G018082F01LogK : Rat) * L2.hi)) = N3.frac (204750184178088937992463225716826558542027769345865808425677769562081927522385621553642705586009390154538676794044036904705911902582564417597005277753854492742205433400125781619) (75184892641067669431957040323148071685705528417475172272094476352774541291151530551779668893701876319986360724788310177858874371811987463119134755312893952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (75184892641067669431957040323148071685705528417475172272094476352774541291151530551779668893701876319986360724788310177858874371811987463119134755312893952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2994287820131 : Int) * 75184892641067669431957040323148071685705528417475172272094476352774541291151530551779668893701876319986360724788310177858874371811987463119134755312893952000000000000000000000 ≤ (204750184178017102115372071120982705359618120624658858040428583138135359157615146545138129303712470650756407847961998172368734528819092779450787908920974965629089894439909362061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1609190964009571682628011370590027827371219305473062853346412416251309305014815160924483927275716297015235798554483744799151443809212582755113836532533981056754497591848206336 rfl
  have hInt115 : (204750184178017102115372071120982705359618120624658858040428583138135359157615146545138129303712470650756407847961998172368734528819092779450787908920974965629089894439909362061 : Int) * 1099511627776 < ((2994287820131 : Int)+1) * 75184892641067669431957040323148071685705528417475172272094476352774541291151530551779668893701876319986360724788310177858874371811987463119134755312893952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73575701677058097749329028952558043858334309112002109418748063936523231986136715390855184966426160022971124926233826433059722928002774880364020918780359970943245502408151793663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082F01LogY) * q11EdgeS001G018082F01LogP6) / ((1 : Rat) - (q11EdgeS001G018082F01LogY ^ 2))))) + ((q11EdgeS001G018082F01LogK : Rat) * L2.lo))) = N3.frac (2994287820131) 1099511627776 := root129_rdn_cert (2994287820131 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (75184892641067669431957040323148071685705528417475172272094476352774541291151530551779668893701876319986360724788310177858874371811987463119134755312893952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2994287820133 : Int)-1) * 75184892641067669431957040323148071685705528417475172272094476352774541291151530551779668893701876319986360724788310177858874371811987463119134755312893952000000000000000000000 < (204750184178088937992463225716826558542027769345865808425677769562081927522385621553642705586009390154538676794044036904705911902582564417597005277753854492742205433400125781619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5408680476153959858209387962632671644276520338201154954423744861528277239457396302593270787658557570307259302495636674851733138953939422199117246666432349963856471050990649343 rfl
  have hInt119 : (204750184178088937992463225716826558542027769345865808425677769562081927522385621553642705586009390154538676794044036904705911902582564417597005277753854492742205433400125781619 : Int) * 1099511627776 ≤ (2994287820133 : Int) * 75184892641067669431957040323148071685705528417475172272094476352774541291151530551779668893701876319986360724788310177858874371811987463119134755312893952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69776212164913709573747652360515400041429008079274017317670731491246264051694134249186398106043318749679101422292673503007141232858048040920017508646461602036143528949009350656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F01LogY) * q11EdgeS001G018082F01LogP6) / ((1 : Rat) - (q11EdgeS001G018082F01LogY ^ 2))))) + ((q11EdgeS001G018082F01LogUp - q11EdgeS001G018082F01LogDown) / q11EdgeS001G018082F01LogDown)) + ((q11EdgeS001G018082F01LogK : Rat) * L2.hi))) = N3.frac (2994287820133) 1099511627776 := root129_rup_cert (2994287820133 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G018082F01LogPositive.lo = N3.frac (2994287820131) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G018082F01LogPositive.hi = N3.frac (2994287820133) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2994287820131 : Int) * 1099511627776 = (2994287820131 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082F01LogY) * q11EdgeS001G018082F01LogP6) / ((1 : Rat) - (q11EdgeS001G018082F01LogY ^ 2))))) + ((q11EdgeS001G018082F01LogK : Rat) * L2.lo))) = q11EdgeS001G018082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2994287820133 : Int) * 1099511627776 = (2994287820133 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G018082F01LogY * q11EdgeS001G018082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F01LogY) * q11EdgeS001G018082F01LogP6) / ((1 : Rat) - (q11EdgeS001G018082F01LogY ^ 2))))) + ((q11EdgeS001G018082F01LogUp - q11EdgeS001G018082F01LogDown) / q11EdgeS001G018082F01LogDown)) + ((q11EdgeS001G018082F01LogK : Rat) * L2.hi))) = q11EdgeS001G018082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G018082F01LogValue : QI := ⟨((2994287820131 : Rat) / 1099511627776), ((2994287820133 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082F01LogValue_exact : logI q11EdgeS001G018082F01LogArgument = q11EdgeS001G018082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082F01LogArgument q11EdgeS001G018082F01LogK q11EdgeS001G018082F01LogPositive q11EdgeS001G018082F01LogValue q11EdgeS001G018082F01LogK_exact q11EdgeS001G018082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F01LogArgument = N3.frac (382294986995693032562203224330458383646839241) (25100897936830131506501887017488256025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt7 : (0 : Int) * 25100897936830131506501887017488256025000000 < (382294986995693032562203224330458383646839241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382294986995693032562203224330458383646839240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082F01LogPositive.lo = N3.frac (2994287820131) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G018082F01LogPositive.hi = N3.frac (2994287820133) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G018082F01LogValue.lo = N3.frac (2994287820131) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G018082F01LogValue.hi = N3.frac (2994287820133) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2994287820131 : Int) * 1099511627776 = (2994287820131 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G018082F01LogPositive.lo = q11EdgeS001G018082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2994287820133 : Int) * 1099511627776 = (2994287820133 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G018082F01LogPositive.hi = q11EdgeS001G018082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082F01AtanMagnitude : Rat := ((19545605489677994211421 : Rat) / 514094385850000000000)
def q11EdgeS001G018082F01AtanReduced : Rat := ((514094385850000000000 : Rat) / 19545605489677994211421)
def q11EdgeS001G018082F01AtanRatio : Rat := ((514094385850000000000 : Rat) / 19545605489677994211421)
def q11EdgeS001G018082F01AtanDown : Rat := ((28919685057 : Rat) / 1099511627776)
def q11EdgeS001G018082F01AtanUp : Rat := ((14459842529 : Rat) / 549755813888)
def q11EdgeS001G018082F01AtanIndex : Nat := 0
theorem q11EdgeS001G018082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082F01AtanArgument = q11EdgeS001G018082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082F01AtanArgument = N3.frac (19545605489677994211421) (514094385850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (0 : Int) * 514094385850000000000 ≤ (19545605489677994211421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19545605489677994211421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082F01AtanMagnitude = N3.frac (19545605489677994211421) (514094385850000000000) := rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19545605489677994211421 : Int) * 514094385850000000000 = (19545605489677994211421 : Int) * 514094385850000000000 := rfl
  have hBridge11 : q11EdgeS001G018082F01AtanArgument = q11EdgeS001G018082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082F01AtanMagnitude = q11EdgeS001G018082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G018082F01AtanMagnitude = N3.frac (19545605489677994211421) (514094385850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (1 : Int) * 514094385850000000000 < (19545605489677994211421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19031511103827994211420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19545605489677994211421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19545605489677994211421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 514094385850000000000 * (19545605489677994211421 : Int) = (514094385850000000000 : Int) * 1 * (19545605489677994211421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082F01AtanMagnitude) = N3.frac (514094385850000000000) (19545605489677994211421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082F01AtanReduced = N3.frac (514094385850000000000) (19545605489677994211421) := rfl
  have hInt14 : (19545605489677994211421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19545605489677994211421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514094385850000000000 : Int) * 19545605489677994211421 = (514094385850000000000 : Int) * 19545605489677994211421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082F01AtanMagnitude) = q11EdgeS001G018082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082F01AtanIndex_exact : atIdx q11EdgeS001G018082F01AtanReduced = q11EdgeS001G018082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G018082F01AtanReduced = N3.frac (514094385850000000000) (19545605489677994211421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19545605489677994211421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19545605489677994211420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (514094385850000000000 : Int) * 8 < (1 : Int) * 19545605489677994211421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15432850402877994211420 rfl
  have hBridge13 : q11EdgeS001G018082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082F01AtanIndex]
theorem q11EdgeS001G018082F01AtanRatio_exact : (q11EdgeS001G018082F01AtanReduced - (q11EdgeS001G018082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082F01AtanReduced * ((q11EdgeS001G018082F01AtanIndex : Rat) / 4)) = q11EdgeS001G018082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G018082F01AtanReduced = N3.frac (514094385850000000000) (19545605489677994211421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19545605489677994211421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19545605489677994211421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((514094385850000000000 : Int) * 1 - (0 : Int) * 19545605489677994211421) * (19545605489677994211421 : Int) = (514094385850000000000 : Int) * 19545605489677994211421 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082F01AtanReduced - ((q11EdgeS001G018082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (514094385850000000000) (19545605489677994211421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19545605489677994211421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514094385850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19545605489677994211421 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082F01AtanReduced * ((q11EdgeS001G018082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082F01AtanReduced * ((q11EdgeS001G018082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19545605489677994211421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19545605489677994211421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (514094385850000000000 : Int) * 1 * (19545605489677994211421 : Int) = (514094385850000000000 : Int) * 19545605489677994211421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082F01AtanReduced - ((q11EdgeS001G018082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082F01AtanReduced * ((q11EdgeS001G018082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (514094385850000000000) (19545605489677994211421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082F01AtanRatio = N3.frac (514094385850000000000) (19545605489677994211421) := rfl
  have hInt35 : (19545605489677994211421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19545605489677994211421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (514094385850000000000 : Int) * 19545605489677994211421 = (514094385850000000000 : Int) * 19545605489677994211421 := rfl
  have hBridge38 : ((q11EdgeS001G018082F01AtanReduced - ((q11EdgeS001G018082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082F01AtanReduced * ((q11EdgeS001G018082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082F01AtanDown_exact : rdn q11EdgeS001G018082F01AtanRatio = q11EdgeS001G018082F01AtanDown := by
  have hBridge1 : q11EdgeS001G018082F01AtanRatio = N3.frac (514094385850000000000) (19545605489677994211421) := rfl
  have hInt2 : 0 < (19545605489677994211421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28919685057 : Int) * 19545605489677994211421 ≤ (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6578664431835607564003 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 < ((28919685057 : Int)+1) * 19545605489677994211421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12966941057842386647417 rfl
  have hBridge5 : (rdn q11EdgeS001G018082F01AtanRatio) = N3.frac (28919685057) 1099511627776 := root129_rdn_cert (28919685057 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28919685057 : Int) * 1099511627776 = (28919685057 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082F01AtanRatio) = q11EdgeS001G018082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082F01AtanUp_exact : rup q11EdgeS001G018082F01AtanRatio = q11EdgeS001G018082F01AtanUp := by
  have hBridge1 : q11EdgeS001G018082F01AtanRatio = N3.frac (514094385850000000000) (19545605489677994211421) := rfl
  have hInt2 : 0 < (19545605489677994211421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28919685058 : Int)-1) * 19545605489677994211421 < (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6578664431835607564002 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 ≤ (28919685058 : Int) * 19545605489677994211421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12966941057842386647418 rfl
  have hBridge5 : (rup q11EdgeS001G018082F01AtanRatio) = N3.frac (28919685058) 1099511627776 := root129_rup_cert (28919685058 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082F01AtanUp = N3.frac (14459842529) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28919685058 : Int) * 549755813888 = (14459842529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082F01AtanRatio) = q11EdgeS001G018082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082F01AtanH0 : Rat := ((993937039805849472355777687841688189113814266736057783192519550255264683860490363898137183637528638248983761570765843507037 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G018082F01AtanH1 : Rat := ((822013828870390673003458390262201986741517441231054401979590257051911932526572778816690589190975081 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G018082F01AtanH2 : Rat := ((135980032307891961453980057430857314219997652311702910176069435105852171357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G018082F01AtanH3 : Rat := ((16067872530949526879783417568933203852150364510471 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G018082F01AtanH4 : Rat := ((13290656882106756299928695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G018082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082F01AtanP1 : Rat := ((836348183796069093249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G018082F01AtanP2 : Rat := ((699478284538983368996243434360285057376001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G018082F01AtanP3 : Rat := ((585007392878968777047541236702034865176930960158660055323717249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G018082F01AtanP4 : Rat := ((489269870541598980390565391879738367559701156359724124390849853423296332575490752001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G018082F01AtanP5 : Rat := ((409199967613604155360408312695402461612085876063060942232255610104004544907263470815338027969621202341249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G018082F01AtanP6 : Rat := ((342233649723048128592609228815474449504826366031959946591255661728299935652419887966781620229102590423583098166370247300128001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G018082F01AtanH6_exact : hsum (-q11EdgeS001G018082F01AtanDown ^ 2) 6 0 = q11EdgeS001G018082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge8 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (-836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082F01AtanH5_exact : hsum (-q11EdgeS001G018082F01AtanDown ^ 2) 5 1 = q11EdgeS001G018082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge8 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (-836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-836348183796069093249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH6)) = q11EdgeS001G018082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F01AtanDown ^ 2) 5 0 q11EdgeS001G018082F01AtanH6 q11EdgeS001G018082F01AtanH5 q11EdgeS001G018082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_db844d2d655792d6 : q11EdgeS001G018082F01AtanH4 = N3.frac (13290656882106756299928695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanH4_exact : hsum (-q11EdgeS001G018082F01AtanDown ^ 2) 4 2 = q11EdgeS001G018082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge8 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (-836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F01AtanH4 = N3.frac (13290656882106756299928695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db844d2d655792d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-836348183796069093249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-836348183796069093249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH5) = N3.frac (-836348183796069093249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-836348183796069093249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290656882106756299928695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH5)) = N3.frac (13290656882106756299928695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290656882106756299928695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290656882106756299928695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH5)) = q11EdgeS001G018082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F01AtanDown ^ 2) 4 1 q11EdgeS001G018082F01AtanH5 q11EdgeS001G018082F01AtanH4 q11EdgeS001G018082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_63b9c6535dda2fef : q11EdgeS001G018082F01AtanH3 = N3.frac (16067872530949526879783417568933203852150364510471) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanH3_exact : hsum (-q11EdgeS001G018082F01AtanDown ^ 2) 3 3 = q11EdgeS001G018082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge8 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (-836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F01AtanH3 = N3.frac (16067872530949526879783417568933203852150364510471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_63b9c6535dda2fef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F01AtanH4 = N3.frac (13290656882106756299928695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db844d2d655792d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-836348183796069093249 : Int) * (13290656882106756299928695 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1235068527200745779587941563701337723556208895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH4) = N3.frac (-1235068527200745779587941563701337723556208895) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1235068527200745779587941563701337723556208895 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067872530949526879783417568933203852150364510471 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH4)) = N3.frac (16067872530949526879783417568933203852150364510471) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067872530949526879783417568933203852150364510471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067872530949526879783417568933203852150364510471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH4)) = q11EdgeS001G018082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F01AtanDown ^ 2) 3 2 q11EdgeS001G018082F01AtanH4 q11EdgeS001G018082F01AtanH3 q11EdgeS001G018082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82b8002c898ab435 : q11EdgeS001G018082F01AtanH2 = N3.frac (135980032307891961453980057430857314219997652311702910176069435105852171357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanH2_exact : hsum (-q11EdgeS001G018082F01AtanDown ^ 2) 2 4 = q11EdgeS001G018082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge8 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (-836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F01AtanH2 = N3.frac (135980032307891961453980057430857314219997652311702910176069435105852171357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82b8002c898ab435
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F01AtanH3 = N3.frac (16067872530949526879783417568933203852150364510471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_63b9c6535dda2fef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-836348183796069093249 : Int) * (16067872530949526879783417568933203852150364510471 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-13438336008726384786770025269482299743721549543949919858848478735910279 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH3) = N3.frac (-13438336008726384786770025269482299743721549543949919858848478735910279) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-13438336008726384786770025269482299743721549543949919858848478735910279 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135980032307891961453980057430857314219997652311702910176069435105852171357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH3)) = N3.frac (135980032307891961453980057430857314219997652311702910176069435105852171357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135980032307891961453980057430857314219997652311702910176069435105852171357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135980032307891961453980057430857314219997652311702910176069435105852171357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH3)) = q11EdgeS001G018082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F01AtanDown ^ 2) 2 3 q11EdgeS001G018082F01AtanH3 q11EdgeS001G018082F01AtanH2 q11EdgeS001G018082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f926760e75b3abfe : q11EdgeS001G018082F01AtanH1 = N3.frac (822013828870390673003458390262201986741517441231054401979590257051911932526572778816690589190975081) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanH1_exact : hsum (-q11EdgeS001G018082F01AtanDown ^ 2) 1 5 = q11EdgeS001G018082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge8 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (-836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F01AtanH1 = N3.frac (822013828870390673003458390262201986741517441231054401979590257051911932526572778816690589190975081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f926760e75b3abfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F01AtanH2 = N3.frac (135980032307891961453980057430857314219997652311702910176069435105852171357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82b8002c898ab435
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-836348183796069093249 : Int) * (135980032307891961453980057430857314219997652311702910176069435105852171357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-113726653053236239541655537691859126841266625418971483340253986547553966324610980716604759868893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH2) = N3.frac (-113726653053236239541655537691859126841266625418971483340253986547553966324610980716604759868893) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-113726653053236239541655537691859126841266625418971483340253986547553966324610980716604759868893 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822013828870390673003458390262201986741517441231054401979590257051911932526572778816690589190975081 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH2)) = N3.frac (822013828870390673003458390262201986741517441231054401979590257051911932526572778816690589190975081) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822013828870390673003458390262201986741517441231054401979590257051911932526572778816690589190975081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822013828870390673003458390262201986741517441231054401979590257051911932526572778816690589190975081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH2)) = q11EdgeS001G018082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F01AtanDown ^ 2) 1 4 q11EdgeS001G018082F01AtanH2 q11EdgeS001G018082F01AtanH1 q11EdgeS001G018082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fe229da188abe8d2 : q11EdgeS001G018082F01AtanH0 = N3.frac (993937039805849472355777687841688189113814266736057783192519550255264683860490363898137183637528638248983761570765843507037) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanH0_exact : hsum (-q11EdgeS001G018082F01AtanDown ^ 2) 0 6 = q11EdgeS001G018082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge8 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (-836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F01AtanH0 = N3.frac (993937039805849472355777687841688189113814266736057783192519550255264683860490363898137183637528638248983761570765843507037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe229da188abe8d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F01AtanH1 = N3.frac (822013828870390673003458390262201986741517441231054401979590257051911932526572778816690589190975081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f926760e75b3abfe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-836348183796069093249 : Int) * (822013828870390673003458390262201986741517441231054401979590257051911932526572778816690589190975081 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-229163257610334661751193379471382503122463503193269247284302012884650615993496034276277375324426853838959638741941442723 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH1) = N3.frac (-229163257610334661751193379471382503122463503193269247284302012884650615993496034276277375324426853838959638741941442723) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-229163257610334661751193379471382503122463503193269247284302012884650615993496034276277375324426853838959638741941442723 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993937039805849472355777687841688189113814266736057783192519550255264683860490363898137183637528638248983761570765843507037 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH1)) = N3.frac (993937039805849472355777687841688189113814266736057783192519550255264683860490363898137183637528638248983761570765843507037) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993937039805849472355777687841688189113814266736057783192519550255264683860490363898137183637528638248983761570765843507037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993937039805849472355777687841688189113814266736057783192519550255264683860490363898137183637528638248983761570765843507037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082F01AtanDown ^ 2)) * q11EdgeS001G018082F01AtanH1)) = q11EdgeS001G018082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F01AtanDown ^ 2) 0 5 q11EdgeS001G018082F01AtanH1 q11EdgeS001G018082F01AtanH0 q11EdgeS001G018082F01AtanH1_exact hBridge33
theorem q11EdgeS001G018082F01AtanP0_exact : (q11EdgeS001G018082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G018082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2dbbd982a33171c3 : q11EdgeS001G018082F01AtanP1 = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanP1_exact : (q11EdgeS001G018082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G018082F01AtanP1 = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2dbbd982a33171c3
  have hBridge2 : q11EdgeS001G018082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge10 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (836348183796069093249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F01AtanP0 * (q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (836348183796069093249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (836348183796069093249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F01AtanP0 * (q11EdgeS001G018082F01AtanDown ^ 2)) = q11EdgeS001G018082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F01AtanDown ^ 2) 0 q11EdgeS001G018082F01AtanP0 q11EdgeS001G018082F01AtanP1 q11EdgeS001G018082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0d19223af7b62f81 : q11EdgeS001G018082F01AtanP2 = N3.frac (699478284538983368996243434360285057376001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanP2_exact : (q11EdgeS001G018082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G018082F01AtanP2 = N3.frac (699478284538983368996243434360285057376001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d19223af7b62f81
  have hBridge2 : q11EdgeS001G018082F01AtanP1 = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2dbbd982a33171c3
  have hBridge3 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge10 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (836348183796069093249 : Int) * (836348183796069093249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (699478284538983368996243434360285057376001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F01AtanP1 * (q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (699478284538983368996243434360285057376001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (699478284538983368996243434360285057376001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (699478284538983368996243434360285057376001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F01AtanP1 * (q11EdgeS001G018082F01AtanDown ^ 2)) = q11EdgeS001G018082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F01AtanDown ^ 2) 1 q11EdgeS001G018082F01AtanP1 q11EdgeS001G018082F01AtanP2 q11EdgeS001G018082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a1501326501ba77a : q11EdgeS001G018082F01AtanP3 = N3.frac (585007392878968777047541236702034865176930960158660055323717249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanP3_exact : (q11EdgeS001G018082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G018082F01AtanP3 = N3.frac (585007392878968777047541236702034865176930960158660055323717249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1501326501ba77a
  have hBridge2 : q11EdgeS001G018082F01AtanP2 = N3.frac (699478284538983368996243434360285057376001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d19223af7b62f81
  have hBridge3 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge10 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (699478284538983368996243434360285057376001 : Int) * (836348183796069093249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (585007392878968777047541236702034865176930960158660055323717249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F01AtanP2 * (q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (585007392878968777047541236702034865176930960158660055323717249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (585007392878968777047541236702034865176930960158660055323717249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (585007392878968777047541236702034865176930960158660055323717249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F01AtanP2 * (q11EdgeS001G018082F01AtanDown ^ 2)) = q11EdgeS001G018082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F01AtanDown ^ 2) 2 q11EdgeS001G018082F01AtanP2 q11EdgeS001G018082F01AtanP3 q11EdgeS001G018082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_83d7c5a02107a746 : q11EdgeS001G018082F01AtanP4 = N3.frac (489269870541598980390565391879738367559701156359724124390849853423296332575490752001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanP4_exact : (q11EdgeS001G018082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G018082F01AtanP4 = N3.frac (489269870541598980390565391879738367559701156359724124390849853423296332575490752001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83d7c5a02107a746
  have hBridge2 : q11EdgeS001G018082F01AtanP3 = N3.frac (585007392878968777047541236702034865176930960158660055323717249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1501326501ba77a
  have hBridge3 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge10 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (585007392878968777047541236702034865176930960158660055323717249 : Int) * (836348183796069093249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (489269870541598980390565391879738367559701156359724124390849853423296332575490752001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F01AtanP3 * (q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (489269870541598980390565391879738367559701156359724124390849853423296332575490752001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (489269870541598980390565391879738367559701156359724124390849853423296332575490752001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (489269870541598980390565391879738367559701156359724124390849853423296332575490752001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F01AtanP3 * (q11EdgeS001G018082F01AtanDown ^ 2)) = q11EdgeS001G018082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F01AtanDown ^ 2) 3 q11EdgeS001G018082F01AtanP3 q11EdgeS001G018082F01AtanP4 q11EdgeS001G018082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac512dba12b8e0ab : q11EdgeS001G018082F01AtanP5 = N3.frac (409199967613604155360408312695402461612085876063060942232255610104004544907263470815338027969621202341249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanP5_exact : (q11EdgeS001G018082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G018082F01AtanP5 = N3.frac (409199967613604155360408312695402461612085876063060942232255610104004544907263470815338027969621202341249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac512dba12b8e0ab
  have hBridge2 : q11EdgeS001G018082F01AtanP4 = N3.frac (489269870541598980390565391879738367559701156359724124390849853423296332575490752001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83d7c5a02107a746
  have hBridge3 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge10 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (489269870541598980390565391879738367559701156359724124390849853423296332575490752001 : Int) * (836348183796069093249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (409199967613604155360408312695402461612085876063060942232255610104004544907263470815338027969621202341249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F01AtanP4 * (q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (409199967613604155360408312695402461612085876063060942232255610104004544907263470815338027969621202341249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (409199967613604155360408312695402461612085876063060942232255610104004544907263470815338027969621202341249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (409199967613604155360408312695402461612085876063060942232255610104004544907263470815338027969621202341249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F01AtanP4 * (q11EdgeS001G018082F01AtanDown ^ 2)) = q11EdgeS001G018082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F01AtanDown ^ 2) 4 q11EdgeS001G018082F01AtanP4 q11EdgeS001G018082F01AtanP5 q11EdgeS001G018082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c34892fd66b36ce4 : q11EdgeS001G018082F01AtanP6 = N3.frac (342233649723048128592609228815474449504826366031959946591255661728299935652419887966781620229102590423583098166370247300128001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanP6_exact : (q11EdgeS001G018082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G018082F01AtanP6 = N3.frac (342233649723048128592609228815474449504826366031959946591255661728299935652419887966781620229102590423583098166370247300128001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c34892fd66b36ce4
  have hBridge2 : q11EdgeS001G018082F01AtanP5 = N3.frac (409199967613604155360408312695402461612085876063060942232255610104004544907263470815338027969621202341249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac512dba12b8e0ab
  have hBridge3 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28919685057 : Int) * (28919685057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836348183796069093249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F01AtanDown ^ 2) = (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanDown) := pow_two q11EdgeS001G018082F01AtanDown
  have hBridge10 : (q11EdgeS001G018082F01AtanDown ^ 2) = N3.frac (836348183796069093249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (409199967613604155360408312695402461612085876063060942232255610104004544907263470815338027969621202341249 : Int) * (836348183796069093249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (342233649723048128592609228815474449504826366031959946591255661728299935652419887966781620229102590423583098166370247300128001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F01AtanP5 * (q11EdgeS001G018082F01AtanDown ^ 2)) = N3.frac (342233649723048128592609228815474449504826366031959946591255661728299935652419887966781620229102590423583098166370247300128001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (342233649723048128592609228815474449504826366031959946591255661728299935652419887966781620229102590423583098166370247300128001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (342233649723048128592609228815474449504826366031959946591255661728299935652419887966781620229102590423583098166370247300128001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F01AtanP5 * (q11EdgeS001G018082F01AtanDown ^ 2)) = q11EdgeS001G018082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F01AtanDown ^ 2) 5 q11EdgeS001G018082F01AtanP5 q11EdgeS001G018082F01AtanP6 q11EdgeS001G018082F01AtanP5_exact hBridge19
def q11EdgeS001G018082F01AtanSeries : QI := ⟨((451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447 : Rat) / (5005 * 2 ^ 520)), ((451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G018082F01AtanShifted : QI := ⟨((451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447 : Rat) / (5005 * 2 ^ 520)), ((451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G018082F01AtanPositive : QI := ⟨((506080783845352888244458316089790191750163907739707005984453688071222874094717897096211032111045236704511560022204578940382401570115235438281127233090191194464440731325249923 : Rat) / (95462799072265625 * 2 ^ 520)), ((506080783845650899100854957528316169222499694228932266669913944866067902677212701545489138210977971043511435418767559416323612956999852719143191682938915793358079962606388861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G018082F01AtanValue : QI := ⟨((1698195807339 : Rat) / 1099511627776), ((1698195807341 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_987fad0c9f1e9e61 : q11EdgeS001G018082F01AtanSeries.lo = N3.frac (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94d808fb4a815e6b : q11EdgeS001G018082F01AtanSeries.hi = N3.frac (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanSeries_exact : atser q11EdgeS001G018082F01AtanRatio = q11EdgeS001G018082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082F01AtanRatio q11EdgeS001G018082F01AtanDown q11EdgeS001G018082F01AtanUp q11EdgeS001G018082F01AtanH0 q11EdgeS001G018082F01AtanP6 q11EdgeS001G018082F01AtanSeries
    q11EdgeS001G018082F01AtanDown_exact q11EdgeS001G018082F01AtanUp_exact q11EdgeS001G018082F01AtanH0_exact q11EdgeS001G018082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F01AtanDown = N3.frac (28919685057) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082F01AtanUp = N3.frac (14459842529) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G018082F01AtanH0 = N3.frac (993937039805849472355777687841688189113814266736057783192519550255264683860490363898137183637528638248983761570765843507037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe229da188abe8d2
  have hBridge7 : q11EdgeS001G018082F01AtanP6 = N3.frac (342233649723048128592609228815474449504826366031959946591255661728299935652419887966781620229102590423583098166370247300128001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c34892fd66b36ce4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28919685057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28919685057 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (28919685057 : Int) * (993937039805849472355777687841688189113814266736057783192519550255264683860490363898137183637528638248983761570765843507037 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (28744346157672039166878718586689280504368164522000182435681253391697538613420052249517450179778301863978694334933727812516458403246109 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanH0) = N3.frac (28744346157672039166878718586689280504368164522000182435681253391697538613420052249517450179778301863978694334933727812516458403246109) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28919685057 : Int) * (342233649723048128592609228815474449504826366031959946591255661728299935652419887966781620229102590423583098166370247300128001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9897289365898207152951495555215170247710028107114084451857654447350562443101348979922548534921827100792887424439741740774906344706981057 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanP6) = N3.frac (9897289365898207152951495555215170247710028107114084451857654447350562443101348979922548534921827100792887424439741740774906344706981057) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9897289365898207152951495555215170247710028107114084451857654447350562443101348979922548534921827100792887424439741740774906344706981057 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9897289365898207152951495555215170247710028107114084451857654447350562443101348979922548534921827100792887424439741740774906344706981057 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanP6) / (13 : Rat)) = N3.frac (9897289365898207152951495555215170247710028107114084451857654447350562443101348979922548534921827100792887424439741740774906344706981057) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((28744346157672039166878718586689280504368164522000182435681253391697538613420052249517450179778301863978694334933727812516458403246109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9897289365898207152951495555215170247710028107114084451857654447350562443101348979922548534921827100792887424439741740774906344706981057 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanH0) - ((q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanP6) / (13 : Rat))) = N3.frac (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((28744346157672039166878718586689280504368164522000182435681253391697538613420052249517450179778301863978694334933727812516458403246109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9897289365898207152951495555215170247710028107114084451857654447350562443101348979922548534921827100792887424439741740774906344706981057 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451747169093353728918318465087529825493043874648937393564613232655938103709237909042402101855903894567886699589435422664994848668599562328059648438523161206337 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanH0) + ((q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanP6) / (13 : Rat))) = N3.frac (451747169093353728918318465087529825493043874648937393564613232655938103709237909042402101855903894567886699589435422664994848668599562328059648438523161206337) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14459842529 : Int) * 1099511627776 - (28919685057 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G018082F01AtanUp - q11EdgeS001G018082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((451747169093353728918318465087529825493043874648937393564613232655938103709237909042402101855903894567886699589435422664994848668599562328059648438523161206337 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanH0) + ((q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G018082F01AtanUp - q11EdgeS001G018082F01AtanDown)) = N3.frac (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082F01AtanSeries.lo = N3.frac (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_987fad0c9f1e9e61
  have hBridge52 : q11EdgeS001G018082F01AtanSeries.hi = N3.frac (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94d808fb4a815e6b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanH0) - ((q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanP6) / (13 : Rat))) = q11EdgeS001G018082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanH0) + ((q11EdgeS001G018082F01AtanDown * q11EdgeS001G018082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G018082F01AtanUp - q11EdgeS001G018082F01AtanDown)) = q11EdgeS001G018082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_34fd26292ca419e4 : q11EdgeS001G018082F01AtanShifted.lo = N3.frac (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d10a34285d0416c : q11EdgeS001G018082F01AtanShifted.hi = N3.frac (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanShifted_exact : atanS q11EdgeS001G018082F01AtanReduced = q11EdgeS001G018082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082F01AtanReduced q11EdgeS001G018082F01AtanRatio q11EdgeS001G018082F01AtanIndex q11EdgeS001G018082F01AtanSeries q11EdgeS001G018082F01AtanShifted
    q11EdgeS001G018082F01AtanIndex_exact q11EdgeS001G018082F01AtanRatio_exact q11EdgeS001G018082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F01AtanSeries.lo = N3.frac (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_987fad0c9f1e9e61
  have hBridge5 : q11EdgeS001G018082F01AtanSeries.hi = N3.frac (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94d808fb4a815e6b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082F01AtanSeries.lo) = N3.frac (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082F01AtanSeries.hi) = N3.frac (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082F01AtanShifted.lo = N3.frac (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34fd26292ca419e4
  have hBridge17 : q11EdgeS001G018082F01AtanShifted.hi = N3.frac (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d10a34285d0416c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082F01AtanSeries.lo) = q11EdgeS001G018082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082F01AtanSeries.hi) = q11EdgeS001G018082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dcb42d0d8011cf4d : q11EdgeS001G018082F01AtanPositive.lo = N3.frac (506080783845352888244458316089790191750163907739707005984453688071222874094717897096211032111045236704511560022204578940382401570115235438281127233090191194464440731325249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3879af767b5c06b8 : q11EdgeS001G018082F01AtanPositive.hi = N3.frac (506080783845650899100854957528316169222499694228932266669913944866067902677212701545489138210977971043511435418767559416323612956999852719143191682938915793358079962606388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F01AtanPositive_exact : atanP q11EdgeS001G018082F01AtanMagnitude = q11EdgeS001G018082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082F01AtanMagnitude q11EdgeS001G018082F01AtanReduced q11EdgeS001G018082F01AtanShifted q11EdgeS001G018082F01AtanPositive
    q11EdgeS001G018082F01AtanReduced_exact q11EdgeS001G018082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F01AtanMagnitude = N3.frac (19545605489677994211421) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (1 : Int) * 514094385850000000000 < (19545605489677994211421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19031511103827994211420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082F01AtanShifted.lo = N3.frac (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34fd26292ca419e4
  have hBridge24 : q11EdgeS001G018082F01AtanShifted.hi = N3.frac (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d10a34285d0416c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (451747169108978080412650006205594719628158672009209127268651413265988184292162894595195028784606026613719476905090356455257488816191279446334486306481143537217 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506080783845352888244458316089790191750163907739707005984453688071222874094717897096211032111045236704511560022204578940382401570115235438281127233090191194464440731325249923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082F01AtanShifted.hi) = N3.frac (506080783845352888244458316089790191750163907739707005984453688071222874094717897096211032111045236704511560022204578940382401570115235438281127233090191194464440731325249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (451747169093353728910697552275788205985271223071421712473876511013460258681307515117942168774715855853346337217545615797384325351780961187662970553098785792447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506080783845650899100854957528316169222499694228932266669913944866067902677212701545489138210977971043511435418767559416323612956999852719143191682938915793358079962606388861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082F01AtanShifted.lo) = N3.frac (506080783845650899100854957528316169222499694228932266669913944866067902677212701545489138210977971043511435418767559416323612956999852719143191682938915793358079962606388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082F01AtanPositive.lo = N3.frac (506080783845352888244458316089790191750163907739707005984453688071222874094717897096211032111045236704511560022204578940382401570115235438281127233090191194464440731325249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcb42d0d8011cf4d
  have hBridge46 : q11EdgeS001G018082F01AtanPositive.hi = N3.frac (506080783845650899100854957528316169222499694228932266669913944866067902677212701545489138210977971043511435418767559416323612956999852719143191682938915793358079962606388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3879af767b5c06b8
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506080783845352888244458316089790191750163907739707005984453688071222874094717897096211032111045236704511560022204578940382401570115235438281127233090191194464440731325249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506080783845352888244458316089790191750163907739707005984453688071222874094717897096211032111045236704511560022204578940382401570115235438281127233090191194464440731325249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082F01AtanShifted.hi) = q11EdgeS001G018082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506080783845650899100854957528316169222499694228932266669913944866067902677212701545489138210977971043511435418767559416323612956999852719143191682938915793358079962606388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506080783845650899100854957528316169222499694228932266669913944866067902677212701545489138210977971043511435418767559416323612956999852719143191682938915793358079962606388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082F01AtanShifted.lo) = q11EdgeS001G018082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082F01AtanValue_exact : atanI q11EdgeS001G018082F01AtanArgument = q11EdgeS001G018082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082F01AtanArgument q11EdgeS001G018082F01AtanMagnitude q11EdgeS001G018082F01AtanPositive q11EdgeS001G018082F01AtanValue
    q11EdgeS001G018082F01AtanMagnitude_exact q11EdgeS001G018082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F01AtanArgument = N3.frac (19545605489677994211421) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (0 : Int) * 514094385850000000000 ≤ (19545605489677994211421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19545605489677994211421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082F01AtanPositive.lo = N3.frac (506080783845352888244458316089790191750163907739707005984453688071222874094717897096211032111045236704511560022204578940382401570115235438281127233090191194464440731325249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcb42d0d8011cf4d
  have hBridge10 : q11EdgeS001G018082F01AtanPositive.hi = N3.frac (506080783845650899100854957528316169222499694228932266669913944866067902677212701545489138210977971043511435418767559416323612956999852719143191682938915793358079962606388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3879af767b5c06b8
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1698195807339 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506080783845352888244458316089790191750163907739707005984453688071222874094717897096211032111045236704511560022204578940382401570115235438281127233090191194464440731325249923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 137886822653357969816736027041084193441645483377995565628941767793441375291769132311987764304494389593457474883985074473408904410028410352023859741689542648901416527748661248 rfl
  have hInt13 : (506080783845352888244458316089790191750163907739707005984453688071222874094717897096211032111045236704511560022204578940382401570115235438281127233090191194464440731325249923 : Int) * 1099511627776 < ((1698195807339 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 189779577197045831371584261611358481695240385430915219798335698152981617728338790631827571937328616537346282197183688634613742970214717492614325870006994951098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G018082F01AtanPositive.lo) = N3.frac (1698195807339) 1099511627776 := root129_rdn_cert (1698195807339 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1698195807341 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506080783845650899100854957528316169222499694228932266669913944866067902677212701545489138210977971043511435418767559416323612956999852719143191682938915793358079962606388861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 137886824614545178601527467058068129930014275977429264456686164247126721360238875423648085242995780598789896607044849040198301005212738288378774817070964927319828135344603135 rfl
  have hInt17 : (506080783845650899100854957528316169222499694228932266669913944866067902677212701545489138210977971043511435418767559416323612956999852719143191682938915793358079962606388861 : Int) * 1099511627776 ≤ (1698195807341 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 189779575235858622586792821594374545206871592831481520970591301699296271659869047520167250998827225532013860474123914067824346375030389556259410794625572672680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G018082F01AtanPositive.hi) = N3.frac (1698195807341) 1099511627776 := root129_rup_cert (1698195807341 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082F01AtanValue.lo = N3.frac (1698195807339) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G018082F01AtanValue.hi = N3.frac (1698195807341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698195807339 : Int) * 1099511627776 = (1698195807339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082F01AtanPositive.lo) = q11EdgeS001G018082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698195807341 : Int) * 1099511627776 = (1698195807341 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082F01AtanPositive.hi) = q11EdgeS001G018082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082F01 : EV := ⟨⟨((1725520806481 : Rat) / 1099511627776), ((862760403243 : Rat) / 549755813888)⟩, ⟨((2994287820131 : Rat) / 2199023255552), ((2994287820133 : Rat) / 2199023255552)⟩, ⟨((1698195807339 : Rat) / 1099511627776), ((1698195807341 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G018082F01AtU_exact : edge q11EdgeS001G018082F01U q11EdgeS001G018082Y = q11EdgeS001G018082F01 := by
  refine q11Edge082_exact q11EdgeS001G018082F01U q11EdgeS001G018082Y q11EdgeS001G018082F01LogArgument q11EdgeS001G018082F01AtanArgument q11EdgeS001G018082F01LogValue q11EdgeS001G018082F01AtanValue q11EdgeS001G018082F01
    q11EdgeS001G018082F01LogArgument_exact q11EdgeS001G018082F01AtanArgument_exact q11EdgeS001G018082F01LogValue_exact q11EdgeS001G018082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F01U = N3.frac (19545605489677994211421) (5010079633781296645000) := rfl
  have hBridge5 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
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
  have hInt17 : 0 < (5010079633781296645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010079633781296644999 rfl
  have hInt18 : (0 : Int) * 5010079633781296645000 ≤ (19545605489677994211421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19545605489677994211421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082F01LogValue.lo = N3.frac (2994287820131) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G018082F01LogValue.hi = N3.frac (2994287820133) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2994287820131 : Int) * (2199023255552 : Int) = (2994287820131 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.lo) = N3.frac (2994287820131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2994287820133 : Int) * (2199023255552 : Int) = (2994287820133 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.hi) = N3.frac (2994287820133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082F01AtanValue.lo = N3.frac (1698195807339) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G018082F01AtanValue.hi = N3.frac (1698195807341) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2994287820131 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795264564579 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.lo) - (1 : Rat)) = N3.frac (795264564579) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19545605489677994211421 : Int) * (795264564579 : Int) * (11017281626852518864255755223040000 : Int) = (15543927439181682145463804033856759 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.lo) - (1 : Rat))) = N3.frac (15543927439181682145463804033856759) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (1698195807339 : Int) * (8607251270978530362699808768 : Int) = (1364113954104668949614296875 : Int) * 1002015926756259329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082F01AtanValue.lo) = N3.frac (1364113954104668949614296875) (8607251270978530362699808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15543927439181682145463804033856759 : Int) * 8607251270978530362699808768 + (1364113954104668949614296875 : Int) * 11017281626852518864255755223040000) * (11017281626852518864255755223040000 : Int) = (17289993300435658400970104033856759 : Int) * 11017281626852518864255755223040000 * 8607251270978530362699808768 := rfl
  have hBridge57 : ((q11EdgeS001G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F01AtanValue.lo)) = N3.frac (17289993300435658400970104033856759) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2994287820133 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (795264564581 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.hi) - (1 : Rat)) = N3.frac (795264564581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19545605489677994211421 : Int) * (795264564581 : Int) * (11017281626852518864255755223040000 : Int) = (15543927439220773356443160022279601 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.hi) - (1 : Rat))) = N3.frac (15543927439220773356443160022279601) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (1698195807341 : Int) * (8607251270978530362699808768 : Int) = (1364113954106275494570078125 : Int) * 1002015926756259329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082F01AtanValue.hi) = N3.frac (1364113954106275494570078125) (8607251270978530362699808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15543927439220773356443160022279601 : Int) * 8607251270978530362699808768 + (1364113954106275494570078125 : Int) * 11017281626852518864255755223040000) * (11017281626852518864255755223040000 : Int) = (17289993300476805989492860022279601 : Int) * 11017281626852518864255755223040000 * 8607251270978530362699808768 := rfl
  have hBridge77 : ((q11EdgeS001G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F01AtanValue.hi)) = N3.frac (17289993300476805989492860022279601) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11017281626852518864255755223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1725520806481 : Int) * 11017281626852518864255755223040000 ≤ (17289993300435658400970104033856759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3283322108071467472200070787497984 rfl
  have hInt80 : (17289993300435658400970104033856759 : Int) * 1099511627776 < ((1725520806481 : Int)+1) * 11017281626852518864255755223040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7733959518781051392055684435542015 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F01AtanValue.lo))) = N3.frac (1725520806481) 1099511627776 := root129_rdn_cert (1725520806481 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11017281626852518864255755223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1725520806486 : Int)-1) * 11017281626852518864255755223040000 < (17289993300476805989492860022279601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4456447636373884063627868295397375 rfl
  have hInt84 : (17289993300476805989492860022279601 : Int) * 1099511627776 ≤ (1725520806486 : Int) * 11017281626852518864255755223040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6560833990478634800627886927642624 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F01AtanValue.hi))) = N3.frac (1725520806486) 1099511627776 := root129_rup_cert (1725520806486 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082F01.g.lo = N3.frac (1725520806481) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1725520806481 : Int) * 1099511627776 = (1725520806481 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F01AtanValue.lo))) = q11EdgeS001G018082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082F01.g.hi = N3.frac (862760403243) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1725520806486 : Int) * 549755813888 = (862760403243 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F01AtanValue.hi))) = q11EdgeS001G018082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082F01.l.lo = N3.frac (2994287820131) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2994287820131 : Int) * 2199023255552 = (2994287820131 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.lo) = q11EdgeS001G018082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082F01.l.hi = N3.frac (2994287820133) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2994287820133 : Int) * 2199023255552 = (2994287820133 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F01LogValue.hi) = q11EdgeS001G018082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082F01.a.lo = N3.frac (1698195807339) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1698195807339 : Int) * 1099511627776 = (1698195807339 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G018082F01AtanValue.lo = q11EdgeS001G018082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082F01.a.hi = N3.frac (1698195807341) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1698195807341 : Int) * 1099511627776 = (1698195807341 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G018082F01AtanValue.hi = q11EdgeS001G018082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082F01_exact : edge (q11EdgeS001G018082X + frequencyEdge 1) q11EdgeS001G018082Y = q11EdgeS001G018082F01 := by
  rw [q11EdgeS001G018082F01U_exact]
  exact q11EdgeS001G018082F01AtU_exact

end Li2Lean.P0.Q11Data
end
