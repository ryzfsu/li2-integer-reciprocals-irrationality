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
def q11EdgeS001G018082F02U : Rat := ((24555685123459290856421 : Rat) / 5010079633781296645000)
def q11EdgeS001G018082F02LogArgument : Rat := ((603245964920042417109727605540357935636929241 : Rat) / 25100897936830131506501887017488256025000000)
def q11EdgeS001G018082F02AtanArgument : Rat := ((24555685123459290856421 : Rat) / 514094385850000000000)
theorem q11EdgeS001G018082F02U_exact : q11EdgeS001G018082X + frequencyEdge 2 = q11EdgeS001G018082F02U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 2 + (5 : Int) * 5010079633781296645000) * (5010079633781296645000 : Int) = (24555685123459290856421 : Int) * 5010079633781296645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G018082X + frequencyEdge 2) = N3.frac (24555685123459290856421) (5010079633781296645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082F02U = N3.frac (24555685123459290856421) (5010079633781296645000) := rfl
  have hInt9 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24555685123459290856421 : Int) * 5010079633781296645000 = (24555685123459290856421 : Int) * 5010079633781296645000 := rfl
  have hBridge12 : (q11EdgeS001G018082X + frequencyEdge 2) = q11EdgeS001G018082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082F02LogArgument_exact : q11EdgeS001G018082F02U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082F02LogArgument := by
  have hBridge1 : q11EdgeS001G018082F02U = N3.frac (24555685123459290856421) (5010079633781296645000) := rfl
  have hInt2 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24555685123459290856421 : Int) * (24555685123459290856421 : Int) * (25100897936830131506501887017488256025000000 : Int) = (602981671882479928429505105540357935636929241 : Int) * 5010079633781296645000 * 5010079633781296645000 := rfl
  have hBridge6 : (q11EdgeS001G018082F02U * q11EdgeS001G018082F02U) = N3.frac (602981671882479928429505105540357935636929241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02U ^ 2) = (q11EdgeS001G018082F02U * q11EdgeS001G018082F02U) := pow_two q11EdgeS001G018082F02U
  have hBridge8 : (q11EdgeS001G018082F02U ^ 2) = N3.frac (602981671882479928429505105540357935636929241) (25100897936830131506501887017488256025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((602981671882479928429505105540357935636929241 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 25100897936830131506501887017488256025000000) * (25100897936830131506501887017488256025000000 : Int) = (603245964920042417109727605540357935636929241 : Int) * 25100897936830131506501887017488256025000000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082F02U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (603245964920042417109727605540357935636929241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082F02LogArgument = N3.frac (603245964920042417109727605540357935636929241) (25100897936830131506501887017488256025000000) := rfl
  have hInt23 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (603245964920042417109727605540357935636929241 : Int) * 25100897936830131506501887017488256025000000 = (603245964920042417109727605540357935636929241 : Int) * 25100897936830131506501887017488256025000000 := rfl
  have hBridge26 : ((q11EdgeS001G018082F02U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082F02AtanArgument_exact : q11EdgeS001G018082F02U / q11EdgeS001G018082Y = q11EdgeS001G018082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G018082F02U = N3.frac (24555685123459290856421) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24555685123459290856421 : Int) * 1002015926756259329 * (514094385850000000000 : Int) = (24555685123459290856421 : Int) * 5010079633781296645000 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082F02U / q11EdgeS001G018082Y) = N3.frac (24555685123459290856421) (514094385850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082F02AtanArgument = N3.frac (24555685123459290856421) (514094385850000000000) := rfl
  have hInt10 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24555685123459290856421 : Int) * 514094385850000000000 = (24555685123459290856421 : Int) * 514094385850000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082F02U / q11EdgeS001G018082Y) = q11EdgeS001G018082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082F02LogK : Int := 5
def q11EdgeS001G018082F02LogDown : Rat := ((103220279103 : Rat) / 137438953472)
def q11EdgeS001G018082F02LogUp : Rat := ((825762232825 : Rat) / 1099511627776)
def q11EdgeS001G018082F02LogY : Rat := ((-34218674369 : Rat) / 240659232575)
theorem q11EdgeS001G018082F02LogK_exact : logRed q11EdgeS001G018082F02LogArgument = q11EdgeS001G018082F02LogK := by
  have hBridge1 : q11EdgeS001G018082F02LogArgument = N3.frac (603245964920042417109727605540357935636929241) (25100897936830131506501887017488256025000000) := rfl
  have hInt2 : (25100897936830131506501887017488256025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6751957906214822636228814386428164015384361 : Int) * 603245964920042417109727605540357935636929241 + (-162268751201035342182238257574087103709017935 : Int) * 25100897936830131506501887017488256025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082F02LogArgument.num = (603245964920042417109727605540357935636929241 : Int) ∧ q11EdgeS001G018082F02LogArgument.den = (25100897936830131506501887017488256025000000 : Nat) := N3.canonical hInt2 (6751957906214822636228814386428164015384361) (-162268751201035342182238257574087103709017935) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 603245964920042417109727605540357935636929241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (603245964920042417109727605540357935636929241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 603245964920042417109727605540357935636929241 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (603245964920042417109727605540357935636929241 : Int) * 1 * (401614366989282104104030192279812096400000000 : Int) = (603245964920042417109727605540357935636929241 : Int) * 25100897936830131506501887017488256025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082F02LogArgument / pow2z (4 : Int)) = N3.frac (603245964920042417109727605540357935636929241) (401614366989282104104030192279812096400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (401614366989282104104030192279812096400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401614366989282104104030192279812096399999999 rfl
  have hInt41 : (4 : Int) * 401614366989282104104030192279812096400000000 < (603245964920042417109727605540357935636929241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203280426802998834913062047501825421310787722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G018082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G018082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 603245964920042417109727605540357935636929241 : Int) - (Nat.log2 25100897936830131506501887017488256025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G018082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G018082F02LogDown_exact : rdn (q11EdgeS001G018082F02LogArgument / pow2z q11EdgeS001G018082F02LogK) = q11EdgeS001G018082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G018082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G018082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F02LogArgument = N3.frac (603245964920042417109727605540357935636929241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (803228733978564208208060384559624192800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (603245964920042417109727605540357935636929241 : Int) * 1 * (803228733978564208208060384559624192800000000 : Int) = (603245964920042417109727605540357935636929241 : Int) * 25100897936830131506501887017488256025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F02LogArgument / pow2z q11EdgeS001G018082F02LogK) = N3.frac (603245964920042417109727605540357935636929241) (803228733978564208208060384559624192800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (803228733978564208208060384559624192800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825762232824 : Int) * 803228733978564208208060384559624192800000000 ≤ (603245964920042417109727605540357935636929241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5734199744581663466422468982444642842198016 rfl
  have hInt18 : (603245964920042417109727605540357935636929241 : Int) * 1099511627776 < ((825762232824 : Int)+1) * 803228733978564208208060384559624192800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797494534233982544741637915577179549957801983 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082F02LogArgument / pow2z q11EdgeS001G018082F02LogK)) = N3.frac (825762232824) 1099511627776 := root129_rdn_cert (825762232824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082F02LogDown = N3.frac (103220279103) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825762232824 : Int) * 137438953472 = (103220279103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082F02LogArgument / pow2z q11EdgeS001G018082F02LogK)) = q11EdgeS001G018082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082F02LogUp_exact : rup (q11EdgeS001G018082F02LogArgument / pow2z q11EdgeS001G018082F02LogK) = q11EdgeS001G018082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G018082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G018082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F02LogArgument = N3.frac (603245964920042417109727605540357935636929241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (803228733978564208208060384559624192800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (603245964920042417109727605540357935636929241 : Int) * 1 * (803228733978564208208060384559624192800000000 : Int) = (603245964920042417109727605540357935636929241 : Int) * 25100897936830131506501887017488256025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F02LogArgument / pow2z q11EdgeS001G018082F02LogK) = N3.frac (603245964920042417109727605540357935636929241) (803228733978564208208060384559624192800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (803228733978564208208060384559624192800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825762232825 : Int)-1) * 803228733978564208208060384559624192800000000 < (603245964920042417109727605540357935636929241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5734199744581663466422468982444642842198015 rfl
  have hInt18 : (603245964920042417109727605540357935636929241 : Int) * 1099511627776 ≤ (825762232825 : Int) * 803228733978564208208060384559624192800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797494534233982544741637915577179549957801984 rfl
  have hBridge19 : (rup (q11EdgeS001G018082F02LogArgument / pow2z q11EdgeS001G018082F02LogK)) = N3.frac (825762232825) 1099511627776 := root129_rup_cert (825762232825 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082F02LogUp = N3.frac (825762232825) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825762232825 : Int) * 1099511627776 = (825762232825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082F02LogArgument / pow2z q11EdgeS001G018082F02LogK)) = q11EdgeS001G018082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082F02LogY_exact : logCoordinate q11EdgeS001G018082F02LogDown = q11EdgeS001G018082F02LogY := by
  have hBridge1 : q11EdgeS001G018082F02LogDown = N3.frac (103220279103) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((103220279103 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-34218674369 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082F02LogDown - (1 : Rat)) = N3.frac (-34218674369) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((103220279103 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (240659232575 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082F02LogDown + (1 : Rat)) = N3.frac (240659232575) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34218674369 : Int) * 137438953472 * (240659232575 : Int) = (-34218674369 : Int) * 137438953472 * (240659232575 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082F02LogDown - (1 : Rat)) / (q11EdgeS001G018082F02LogDown + (1 : Rat))) = N3.frac (-34218674369) (240659232575) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082F02LogDown = ((q11EdgeS001G018082F02LogDown - (1 : Rat)) / (q11EdgeS001G018082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082F02LogDown = N3.frac (-34218674369) (240659232575) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt23 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34218674369 : Int) * 240659232575 = (-34218674369 : Int) * 240659232575 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082F02LogDown = q11EdgeS001G018082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082F02LogH0 : Rat := ((41335055830947491408136138245085854975008473314748971236505748951646729530724897798367339193353598030250398230571508 : Rat) / 41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375)
def q11EdgeS001G018082F02LogH1 : Rat := ((239195118631695467133482943763840452169141165006540113863736700107240638013937423412388233653 : Rat) / 708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375)
def q11EdgeS001G018082F02LogH2 : Rat := ((2483769313097142323452133718624342571045457115576858193395304350290848 : Rat) / 12239275602141321205892775941576074705391940080240297818061066162109375)
def q11EdgeS001G018082F02LogH3 : Rat := ((30671834082053887182658344508472687276847490093 : Rat) / 211324893769141847184934121676505328008712109375)
def q11EdgeS001G018082F02LogH4 : Rat := ((58874889776328388215484 : Rat) / 521251796012291470175625)
def q11EdgeS001G018082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082F02LogP1 : Rat := ((1170917675571657548161 : Rat) / 57916866223587941130625)
def q11EdgeS001G018082F02LogP2 : Rat := ((1371048202966133479704549643719446034481921 : Rat) / 3354363393160981701348160661531830603312890625)
def q11EdgeS001G018082F02LogP3 : Rat := ((1605384574913803171913475908472210206988905379482764220741297281 : Rat) / 194274215907005098506234538755175788974475239368893616159699462890625)
def q11EdgeS001G018082F02LogP4 : Rat := ((1879773174856663945415266461088595594351083572070826939687926857540167460534875850241 : Rat) / 11251753773378454700916172850019020152210304233594393896140639620261559478631494293212890625)
def q11EdgeS001G018082F02LogP5 : Rat := ((2201059636505119929459349957771356284477215778405474592190367207378736391874664753040560767854300280956801 : Rat) / 651666318073510788498461697174568234049893399320262239589419892935300787075605134032691209469740681552886962890625)
def q11EdgeS001G018082F02LogP6 : Rat := ((2577259633371172508559364809362973953393132511143677512310134623331279536744156417540117130129185562065901005849693298817992961 : Rat) / 37742470966281632849251023961401926305563101531365851211435885972924496646964677129271044957386276955406536172214855947554111480712890625)
theorem q11EdgeS001G018082F02LogH6_exact : hsum (q11EdgeS001G018082F02LogY ^ 2) 6 0 = q11EdgeS001G018082F02LogH6 := by
  have hBridge1 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt2 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge6 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge8 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082F02LogH5_exact : hsum (q11EdgeS001G018082F02LogY ^ 2) 5 1 = q11EdgeS001G018082F02LogH5 := by
  have hBridge1 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt2 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge6 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge8 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170917675571657548161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57916866223587941130625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH6)) = q11EdgeS001G018082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F02LogY ^ 2) 5 0 q11EdgeS001G018082F02LogH6 q11EdgeS001G018082F02LogH5 q11EdgeS001G018082F02LogH6_exact hBridge32
theorem q11EdgeS001G018082F02LogH4_exact : hsum (q11EdgeS001G018082F02LogY ^ 2) 4 2 = q11EdgeS001G018082F02LogH4 := by
  have hBridge1 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt2 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge6 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge8 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F02LogH4 = N3.frac (58874889776328388215484) (521251796012291470175625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170917675571657548161 : Int) * (1 : Int) * (57916866223587941130625 : Int) = (106447061415605231651 : Int) * 57916866223587941130625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH5) = N3.frac (106447061415605231651) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (521251796012291470175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57916866223587941130625 + (106447061415605231651 : Int) * 9) * (521251796012291470175625 : Int) = (58874889776328388215484 : Int) * 9 * 57916866223587941130625 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH5)) = N3.frac (58874889776328388215484) (521251796012291470175625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521251796012291470175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521251796012291470175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58874889776328388215484 : Int) * 521251796012291470175625 = (58874889776328388215484 : Int) * 521251796012291470175625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH5)) = q11EdgeS001G018082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F02LogY ^ 2) 4 1 q11EdgeS001G018082F02LogH5 q11EdgeS001G018082F02LogH4 q11EdgeS001G018082F02LogH5_exact hBridge32
theorem q11EdgeS001G018082F02LogH3_exact : hsum (q11EdgeS001G018082F02LogY ^ 2) 3 3 = q11EdgeS001G018082F02LogH3 := by
  have hBridge1 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt2 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge6 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge8 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F02LogH3 = N3.frac (30671834082053887182658344508472687276847490093) (211324893769141847184934121676505328008712109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F02LogH4 = N3.frac (58874889776328388215484) (521251796012291470175625) := rfl
  have hInt19 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (521251796012291470175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30189270538448835312133445953786475429816015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170917675571657548161 : Int) * (58874889776328388215484 : Int) * (30189270538448835312133445953786475429816015625 : Int) = (68937649086435981503556936383744549575924924 : Int) * 57916866223587941130625 * 521251796012291470175625 := rfl
  have hBridge23 : ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH4) = N3.frac (68937649086435981503556936383744549575924924) (30189270538448835312133445953786475429816015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30189270538448835312133445953786475429816015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (211324893769141847184934121676505328008712109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30189270538448835312133445953786475429816015625 + (68937649086435981503556936383744549575924924 : Int) * 7) * (211324893769141847184934121676505328008712109375 : Int) = (30671834082053887182658344508472687276847490093 : Int) * 7 * 30189270538448835312133445953786475429816015625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH4)) = N3.frac (30671834082053887182658344508472687276847490093) (211324893769141847184934121676505328008712109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (211324893769141847184934121676505328008712109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (211324893769141847184934121676505328008712109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30671834082053887182658344508472687276847490093 : Int) * 211324893769141847184934121676505328008712109375 = (30671834082053887182658344508472687276847490093 : Int) * 211324893769141847184934121676505328008712109375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH4)) = q11EdgeS001G018082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F02LogY ^ 2) 3 2 q11EdgeS001G018082F02LogH4 q11EdgeS001G018082F02LogH3 q11EdgeS001G018082F02LogH4_exact hBridge32
theorem q11EdgeS001G018082F02LogH2_exact : hsum (q11EdgeS001G018082F02LogY ^ 2) 2 4 = q11EdgeS001G018082F02LogH2 := by
  have hBridge1 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt2 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge6 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge8 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F02LogH2 = N3.frac (2483769313097142323452133718624342571045457115576858193395304350290848) (12239275602141321205892775941576074705391940080240297818061066162109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F02LogH3 = N3.frac (30671834082053887182658344508472687276847490093) (211324893769141847184934121676505328008712109375) := rfl
  have hInt19 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (211324893769141847184934121676505328008712109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12239275602141321205892775941576074705391940080240297818061066162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170917675571657548161 : Int) * (30671834082053887182658344508472687276847490093 : Int) * (12239275602141321205892775941576074705391940080240297818061066162109375 : Int) = (35914192668878082273578530309127629967069099528798629783091117868973 : Int) * 57916866223587941130625 * 211324893769141847184934121676505328008712109375 := rfl
  have hBridge23 : ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH3) = N3.frac (35914192668878082273578530309127629967069099528798629783091117868973) (12239275602141321205892775941576074705391940080240297818061066162109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12239275602141321205892775941576074705391940080240297818061066162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12239275602141321205892775941576074705391940080240297818061066162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12239275602141321205892775941576074705391940080240297818061066162109375 + (35914192668878082273578530309127629967069099528798629783091117868973 : Int) * 5) * (12239275602141321205892775941576074705391940080240297818061066162109375 : Int) = (2483769313097142323452133718624342571045457115576858193395304350290848 : Int) * 5 * 12239275602141321205892775941576074705391940080240297818061066162109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH3)) = N3.frac (2483769313097142323452133718624342571045457115576858193395304350290848) (12239275602141321205892775941576074705391940080240297818061066162109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12239275602141321205892775941576074705391940080240297818061066162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12239275602141321205892775941576074705391940080240297818061066162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2483769313097142323452133718624342571045457115576858193395304350290848 : Int) * 12239275602141321205892775941576074705391940080240297818061066162109375 = (2483769313097142323452133718624342571045457115576858193395304350290848 : Int) * 12239275602141321205892775941576074705391940080240297818061066162109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH3)) = q11EdgeS001G018082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F02LogY ^ 2) 2 3 q11EdgeS001G018082F02LogH3 q11EdgeS001G018082F02LogH2 q11EdgeS001G018082F02LogH3_exact hBridge32
theorem q11EdgeS001G018082F02LogH1_exact : hsum (q11EdgeS001G018082F02LogY ^ 2) 1 5 = q11EdgeS001G018082F02LogH1 := by
  have hBridge1 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt2 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge6 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge8 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F02LogH1 = N3.frac (239195118631695467133482943763840452169141165006540113863736700107240638013937423412388233653) (708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F02LogH2 = N3.frac (2483769313097142323452133718624342571045457115576858193395304350290848) (12239275602141321205892775941576074705391940080240297818061066162109375) := rfl
  have hInt19 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12239275602141321205892775941576074705391940080240297818061066162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170917675571657548161 : Int) * (2483769313097142323452133718624342571045457115576858193395304350290848 : Int) * (708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 : Int) = (2908289390747918414243313913441028972724776101057842044783268081747888962676043254917530528 : Int) * 57916866223587941130625 * 12239275602141321205892775941576074705391940080240297818061066162109375 := rfl
  have hBridge23 : ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH2) = N3.frac (2908289390747918414243313913441028972724776101057842044783268081747888962676043254917530528) (708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 + (2908289390747918414243313913441028972724776101057842044783268081747888962676043254917530528 : Int) * 3) * (708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 : Int) = (239195118631695467133482943763840452169141165006540113863736700107240638013937423412388233653 : Int) * 3 * 708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH2)) = N3.frac (239195118631695467133482943763840452169141165006540113863736700107240638013937423412388233653) (708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239195118631695467133482943763840452169141165006540113863736700107240638013937423412388233653 : Int) * 708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 = (239195118631695467133482943763840452169141165006540113863736700107240638013937423412388233653 : Int) * 708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH2)) = q11EdgeS001G018082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F02LogY ^ 2) 1 4 q11EdgeS001G018082F02LogH2 q11EdgeS001G018082F02LogH1 q11EdgeS001G018082F02LogH2_exact hBridge32
theorem q11EdgeS001G018082F02LogH0_exact : hsum (q11EdgeS001G018082F02LogY ^ 2) 0 6 = q11EdgeS001G018082F02LogH0 := by
  have hBridge1 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt2 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge6 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge8 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F02LogH0 = N3.frac (41335055830947491408136138245085854975008473314748971236505748951646729530724897798367339193353598030250398230571508) (41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F02LogH1 = N3.frac (239195118631695467133482943763840452169141165006540113863736700107240638013937423412388233653) (708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375) := rfl
  have hInt19 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1170917675571657548161 : Int) * (239195118631695467133482943763840452169141165006540113863736700107240638013937423412388233653 : Int) * (41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 : Int) = (280077792316311732733051323088056229865189157572450142372295696722779944961774354307792996759935092418519568462133 : Int) * 57916866223587941130625 * 708860487722842646157718889551198269589249166716446815456860296076478247153784140472412109375 := rfl
  have hBridge23 : ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH1) = N3.frac (280077792316311732733051323088056229865189157572450142372295696722779944961774354307792996759935092418519568462133) (41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 + (280077792316311732733051323088056229865189157572450142372295696722779944961774354307792996759935092418519568462133 : Int) * 1) * (41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 : Int) = (41335055830947491408136138245085854975008473314748971236505748951646729530724897798367339193353598030250398230571508 : Int) * 1 * 41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH1)) = N3.frac (41335055830947491408136138245085854975008473314748971236505748951646729530724897798367339193353598030250398230571508) (41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41335055830947491408136138245085854975008473314748971236505748951646729530724897798367339193353598030250398230571508 : Int) * 41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 = (41335055830947491408136138245085854975008473314748971236505748951646729530724897798367339193353598030250398230571508 : Int) * 41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082F02LogY ^ 2) * q11EdgeS001G018082F02LogH1)) = q11EdgeS001G018082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F02LogY ^ 2) 0 5 q11EdgeS001G018082F02LogH1 q11EdgeS001G018082F02LogH0 q11EdgeS001G018082F02LogH1_exact hBridge32
theorem q11EdgeS001G018082F02LogP0_exact : (q11EdgeS001G018082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082F02LogP0 := by
  have hBridge1 : q11EdgeS001G018082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082F02LogP1_exact : (q11EdgeS001G018082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082F02LogP1 := by
  have hBridge1 : q11EdgeS001G018082F02LogP1 = N3.frac (1170917675571657548161) (57916866223587941130625) := rfl
  have hBridge2 : q11EdgeS001G018082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt4 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge8 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge10 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1170917675571657548161 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 1 * 57916866223587941130625 := rfl
  have hBridge15 : (q11EdgeS001G018082F02LogP0 * (q11EdgeS001G018082F02LogY ^ 2)) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1170917675571657548161 : Int) * 57916866223587941130625 = (1170917675571657548161 : Int) * 57916866223587941130625 := rfl
  have hBridge19 : (q11EdgeS001G018082F02LogP0 * (q11EdgeS001G018082F02LogY ^ 2)) = q11EdgeS001G018082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F02LogY ^ 2) 0 q11EdgeS001G018082F02LogP0 q11EdgeS001G018082F02LogP1 q11EdgeS001G018082F02LogP0_exact hBridge19
theorem q11EdgeS001G018082F02LogP2_exact : (q11EdgeS001G018082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082F02LogP2 := by
  have hBridge1 : q11EdgeS001G018082F02LogP2 = N3.frac (1371048202966133479704549643719446034481921) (3354363393160981701348160661531830603312890625) := rfl
  have hBridge2 : q11EdgeS001G018082F02LogP1 = N3.frac (1170917675571657548161) (57916866223587941130625) := rfl
  have hBridge3 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt4 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge8 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge10 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge9.trans hBridge8
  have hInt11 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3354363393160981701348160661531830603312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1170917675571657548161 : Int) * (1170917675571657548161 : Int) * (3354363393160981701348160661531830603312890625 : Int) = (1371048202966133479704549643719446034481921 : Int) * 57916866223587941130625 * 57916866223587941130625 := rfl
  have hBridge15 : (q11EdgeS001G018082F02LogP1 * (q11EdgeS001G018082F02LogY ^ 2)) = N3.frac (1371048202966133479704549643719446034481921) (3354363393160981701348160661531830603312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3354363393160981701348160661531830603312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3354363393160981701348160661531830603312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1371048202966133479704549643719446034481921 : Int) * 3354363393160981701348160661531830603312890625 = (1371048202966133479704549643719446034481921 : Int) * 3354363393160981701348160661531830603312890625 := rfl
  have hBridge19 : (q11EdgeS001G018082F02LogP1 * (q11EdgeS001G018082F02LogY ^ 2)) = q11EdgeS001G018082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F02LogY ^ 2) 1 q11EdgeS001G018082F02LogP1 q11EdgeS001G018082F02LogP2 q11EdgeS001G018082F02LogP1_exact hBridge19
theorem q11EdgeS001G018082F02LogP3_exact : (q11EdgeS001G018082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082F02LogP3 := by
  have hBridge1 : q11EdgeS001G018082F02LogP3 = N3.frac (1605384574913803171913475908472210206988905379482764220741297281) (194274215907005098506234538755175788974475239368893616159699462890625) := rfl
  have hBridge2 : q11EdgeS001G018082F02LogP2 = N3.frac (1371048202966133479704549643719446034481921) (3354363393160981701348160661531830603312890625) := rfl
  have hBridge3 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt4 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge8 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge10 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge9.trans hBridge8
  have hInt11 : (3354363393160981701348160661531830603312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (194274215907005098506234538755175788974475239368893616159699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1371048202966133479704549643719446034481921 : Int) * (1170917675571657548161 : Int) * (194274215907005098506234538755175788974475239368893616159699462890625 : Int) = (1605384574913803171913475908472210206988905379482764220741297281 : Int) * 3354363393160981701348160661531830603312890625 * 57916866223587941130625 := rfl
  have hBridge15 : (q11EdgeS001G018082F02LogP2 * (q11EdgeS001G018082F02LogY ^ 2)) = N3.frac (1605384574913803171913475908472210206988905379482764220741297281) (194274215907005098506234538755175788974475239368893616159699462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194274215907005098506234538755175788974475239368893616159699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (194274215907005098506234538755175788974475239368893616159699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1605384574913803171913475908472210206988905379482764220741297281 : Int) * 194274215907005098506234538755175788974475239368893616159699462890625 = (1605384574913803171913475908472210206988905379482764220741297281 : Int) * 194274215907005098506234538755175788974475239368893616159699462890625 := rfl
  have hBridge19 : (q11EdgeS001G018082F02LogP2 * (q11EdgeS001G018082F02LogY ^ 2)) = q11EdgeS001G018082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F02LogY ^ 2) 2 q11EdgeS001G018082F02LogP2 q11EdgeS001G018082F02LogP3 q11EdgeS001G018082F02LogP2_exact hBridge19
theorem q11EdgeS001G018082F02LogP4_exact : (q11EdgeS001G018082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082F02LogP4 := by
  have hBridge1 : q11EdgeS001G018082F02LogP4 = N3.frac (1879773174856663945415266461088595594351083572070826939687926857540167460534875850241) (11251753773378454700916172850019020152210304233594393896140639620261559478631494293212890625) := rfl
  have hBridge2 : q11EdgeS001G018082F02LogP3 = N3.frac (1605384574913803171913475908472210206988905379482764220741297281) (194274215907005098506234538755175788974475239368893616159699462890625) := rfl
  have hBridge3 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt4 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge8 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge10 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge9.trans hBridge8
  have hInt11 : (194274215907005098506234538755175788974475239368893616159699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11251753773378454700916172850019020152210304233594393896140639620261559478631494293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1605384574913803171913475908472210206988905379482764220741297281 : Int) * (1170917675571657548161 : Int) * (11251753773378454700916172850019020152210304233594393896140639620261559478631494293212890625 : Int) = (1879773174856663945415266461088595594351083572070826939687926857540167460534875850241 : Int) * 194274215907005098506234538755175788974475239368893616159699462890625 * 57916866223587941130625 := rfl
  have hBridge15 : (q11EdgeS001G018082F02LogP3 * (q11EdgeS001G018082F02LogY ^ 2)) = N3.frac (1879773174856663945415266461088595594351083572070826939687926857540167460534875850241) (11251753773378454700916172850019020152210304233594393896140639620261559478631494293212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11251753773378454700916172850019020152210304233594393896140639620261559478631494293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11251753773378454700916172850019020152210304233594393896140639620261559478631494293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1879773174856663945415266461088595594351083572070826939687926857540167460534875850241 : Int) * 11251753773378454700916172850019020152210304233594393896140639620261559478631494293212890625 = (1879773174856663945415266461088595594351083572070826939687926857540167460534875850241 : Int) * 11251753773378454700916172850019020152210304233594393896140639620261559478631494293212890625 := rfl
  have hBridge19 : (q11EdgeS001G018082F02LogP3 * (q11EdgeS001G018082F02LogY ^ 2)) = q11EdgeS001G018082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F02LogY ^ 2) 3 q11EdgeS001G018082F02LogP3 q11EdgeS001G018082F02LogP4 q11EdgeS001G018082F02LogP3_exact hBridge19
theorem q11EdgeS001G018082F02LogP5_exact : (q11EdgeS001G018082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082F02LogP5 := by
  have hBridge1 : q11EdgeS001G018082F02LogP5 = N3.frac (2201059636505119929459349957771356284477215778405474592190367207378736391874664753040560767854300280956801) (651666318073510788498461697174568234049893399320262239589419892935300787075605134032691209469740681552886962890625) := rfl
  have hBridge2 : q11EdgeS001G018082F02LogP4 = N3.frac (1879773174856663945415266461088595594351083572070826939687926857540167460534875850241) (11251753773378454700916172850019020152210304233594393896140639620261559478631494293212890625) := rfl
  have hBridge3 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt4 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge8 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge10 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge9.trans hBridge8
  have hInt11 : (11251753773378454700916172850019020152210304233594393896140639620261559478631494293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (651666318073510788498461697174568234049893399320262239589419892935300787075605134032691209469740681552886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1879773174856663945415266461088595594351083572070826939687926857540167460534875850241 : Int) * (1170917675571657548161 : Int) * (651666318073510788498461697174568234049893399320262239589419892935300787075605134032691209469740681552886962890625 : Int) = (2201059636505119929459349957771356284477215778405474592190367207378736391874664753040560767854300280956801 : Int) * 11251753773378454700916172850019020152210304233594393896140639620261559478631494293212890625 * 57916866223587941130625 := rfl
  have hBridge15 : (q11EdgeS001G018082F02LogP4 * (q11EdgeS001G018082F02LogY ^ 2)) = N3.frac (2201059636505119929459349957771356284477215778405474592190367207378736391874664753040560767854300280956801) (651666318073510788498461697174568234049893399320262239589419892935300787075605134032691209469740681552886962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (651666318073510788498461697174568234049893399320262239589419892935300787075605134032691209469740681552886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (651666318073510788498461697174568234049893399320262239589419892935300787075605134032691209469740681552886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2201059636505119929459349957771356284477215778405474592190367207378736391874664753040560767854300280956801 : Int) * 651666318073510788498461697174568234049893399320262239589419892935300787075605134032691209469740681552886962890625 = (2201059636505119929459349957771356284477215778405474592190367207378736391874664753040560767854300280956801 : Int) * 651666318073510788498461697174568234049893399320262239589419892935300787075605134032691209469740681552886962890625 := rfl
  have hBridge19 : (q11EdgeS001G018082F02LogP4 * (q11EdgeS001G018082F02LogY ^ 2)) = q11EdgeS001G018082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F02LogY ^ 2) 4 q11EdgeS001G018082F02LogP4 q11EdgeS001G018082F02LogP5 q11EdgeS001G018082F02LogP4_exact hBridge19
theorem q11EdgeS001G018082F02LogP6_exact : (q11EdgeS001G018082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082F02LogP6 := by
  have hBridge1 : q11EdgeS001G018082F02LogP6 = N3.frac (2577259633371172508559364809362973953393132511143677512310134623331279536744156417540117130129185562065901005849693298817992961) (37742470966281632849251023961401926305563101531365851211435885972924496646964677129271044957386276955406536172214855947554111480712890625) := rfl
  have hBridge2 : q11EdgeS001G018082F02LogP5 = N3.frac (2201059636505119929459349957771356284477215778405474592190367207378736391874664753040560767854300280956801) (651666318073510788498461697174568234049893399320262239589419892935300787075605134032691209469740681552886962890625) := rfl
  have hBridge3 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hInt4 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge8 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge10 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge9.trans hBridge8
  have hInt11 : (651666318073510788498461697174568234049893399320262239589419892935300787075605134032691209469740681552886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37742470966281632849251023961401926305563101531365851211435885972924496646964677129271044957386276955406536172214855947554111480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2201059636505119929459349957771356284477215778405474592190367207378736391874664753040560767854300280956801 : Int) * (1170917675571657548161 : Int) * (37742470966281632849251023961401926305563101531365851211435885972924496646964677129271044957386276955406536172214855947554111480712890625 : Int) = (2577259633371172508559364809362973953393132511143677512310134623331279536744156417540117130129185562065901005849693298817992961 : Int) * 651666318073510788498461697174568234049893399320262239589419892935300787075605134032691209469740681552886962890625 * 57916866223587941130625 := rfl
  have hBridge15 : (q11EdgeS001G018082F02LogP5 * (q11EdgeS001G018082F02LogY ^ 2)) = N3.frac (2577259633371172508559364809362973953393132511143677512310134623331279536744156417540117130129185562065901005849693298817992961) (37742470966281632849251023961401926305563101531365851211435885972924496646964677129271044957386276955406536172214855947554111480712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37742470966281632849251023961401926305563101531365851211435885972924496646964677129271044957386276955406536172214855947554111480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37742470966281632849251023961401926305563101531365851211435885972924496646964677129271044957386276955406536172214855947554111480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2577259633371172508559364809362973953393132511143677512310134623331279536744156417540117130129185562065901005849693298817992961 : Int) * 37742470966281632849251023961401926305563101531365851211435885972924496646964677129271044957386276955406536172214855947554111480712890625 = (2577259633371172508559364809362973953393132511143677512310134623331279536744156417540117130129185562065901005849693298817992961 : Int) * 37742470966281632849251023961401926305563101531365851211435885972924496646964677129271044957386276955406536172214855947554111480712890625 := rfl
  have hBridge19 : (q11EdgeS001G018082F02LogP5 * (q11EdgeS001G018082F02LogY ^ 2)) = q11EdgeS001G018082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F02LogY ^ 2) 5 q11EdgeS001G018082F02LogP5 q11EdgeS001G018082F02LogP6 q11EdgeS001G018082F02LogP5_exact hBridge19
def q11EdgeS001G018082F02LogPositive : QI := ⟨((218488174635 : Rat) / 68719476736), ((3495810794205 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082F02LogPositive_exact : logPos q11EdgeS001G018082F02LogArgument q11EdgeS001G018082F02LogK = q11EdgeS001G018082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082F02LogArgument q11EdgeS001G018082F02LogK q11EdgeS001G018082F02LogDown q11EdgeS001G018082F02LogUp q11EdgeS001G018082F02LogY q11EdgeS001G018082F02LogH0 q11EdgeS001G018082F02LogP6 q11EdgeS001G018082F02LogPositive
    q11EdgeS001G018082F02LogDown_exact q11EdgeS001G018082F02LogUp_exact q11EdgeS001G018082F02LogY_exact q11EdgeS001G018082F02LogH0_exact q11EdgeS001G018082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F02LogDown = N3.frac (103220279103) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G018082F02LogUp = N3.frac (825762232825) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G018082F02LogY = N3.frac (-34218674369) (240659232575) := rfl
  have hBridge7 : q11EdgeS001G018082F02LogH0 = N3.frac (41335055830947491408136138245085854975008473314748971236505748951646729530724897798367339193353598030250398230571508) (41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375) := rfl
  have hBridge8 : q11EdgeS001G018082F02LogP6 = N3.frac (2577259633371172508559364809362973953393132511143677512310134623331279536744156417540117130129185562065901005849693298817992961) (37742470966281632849251023961401926305563101531365851211435885972924496646964677129271044957386276955406536172214855947554111480712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (103220279103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103220279102 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (240659232575 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240659232574 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34218674369 : Int) * 1 < (0 : Int) * 240659232575 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34218674368 rfl
  have hBridge16 : q11EdgeS001G018082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G018082F02LogY) = N3.frac (34218674369) (240659232575) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34218674369) (240659232575))
  have hInt18 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34218674369 : Int) * (41335055830947491408136138245085854975008473314748971236505748951646729530724897798367339193353598030250398230571508 : Int) * (9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625 : Int) = (-1414430815503626921232435791829759985837773581373221091719737508772862564135691458283136999702337900071658188584500213021278452 : Int) * 240659232575 * 41054978038631179675403086921997798745143284157176521094133453254923949585763123444059546196593662937831878662109375 := rfl
  have hBridge22 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogH0) = N3.frac (-1414430815503626921232435791829759985837773581373221091719737508772862564135691458283136999702337900071658188584500213021278452) (9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1414430815503626921232435791829759985837773581373221091719737508772862564135691458283136999702337900071658188584500213021278452 : Int) * (9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625 : Int) = (-2828861631007253842464871583659519971675547162746442183439475017545725128271382916566273999404675800143316377169000426042556904 : Int) * 1 * 9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogH0)) = N3.frac (-2828861631007253842464871583659519971675547162746442183439475017545725128271382916566273999404675800143316377169000426042556904) (9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37742470966281632849251023961401926305563101531365851211435885972924496646964677129271044957386276955406536172214855947554111480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9083074098229556462818662090083924005823520967775313044105794382059216591476679901063023748612904989924544492344205270352546917234361171722412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34218674369 : Int) * (2577259633371172508559364809362973953393132511143677512310134623331279536744156417540117130129185562065901005849693298817992961 : Int) * (9083074098229556462818662090083924005823520967775313044105794382059216591476679901063023748612904989924544492344205270352546917234361171722412109375 : Int) = (88190408158696477782117769717069368036588184039692764566888485614325524479961458915406868070009399651509305437760219150774313730593116609 : Int) * 240659232575 * 37742470966281632849251023961401926305563101531365851211435885972924496646964677129271044957386276955406536172214855947554111480712890625 := rfl
  have hBridge32 : ((-q11EdgeS001G018082F02LogY) * q11EdgeS001G018082F02LogP6) = N3.frac (88190408158696477782117769717069368036588184039692764566888485614325524479961458915406868070009399651509305437760219150774313730593116609) (9083074098229556462818662090083924005823520967775313044105794382059216591476679901063023748612904989924544492344205270352546917234361171722412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (240659232575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34218674369 : Int) * (-34218674369 : Int) * (57916866223587941130625 : Int) = (1170917675571657548161 : Int) * 240659232575 * 240659232575 := rfl
  have hBridge37 : (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) = N3.frac (1170917675571657548161) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G018082F02LogY ^ 2) = (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogY) := pow_two q11EdgeS001G018082F02LogY
  have hBridge39 : (q11EdgeS001G018082F02LogY ^ 2) = N3.frac (1170917675571657548161) (57916866223587941130625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57916866223587941130625 - (1170917675571657548161 : Int) * 1) * (57916866223587941130625 : Int) = (56745948548016283582464 : Int) * 1 * 57916866223587941130625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G018082F02LogY ^ 2)) = N3.frac (56745948548016283582464) (57916866223587941130625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9083074098229556462818662090083924005823520967775313044105794382059216591476679901063023748612904989924544492344205270352546917234361171722412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57916866223587941130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8899439645890826107149609814972535750482555173112006208408004415581783454735780172315891058904936527227054143107023027884523520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56745948548016283582464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (88190408158696477782117769717069368036588184039692764566888485614325524479961458915406868070009399651509305437760219150774313730593116609 : Int) * 57916866223587941130625 * (8899439645890826107149609814972535750482555173112006208408004415581783454735780172315891058904936527227054143107023027884523520000000000000000000000 : Int) = (88190408158696477782117769717069368036588184039692764566888485614325524479961458915406868070009399651509305437760219150774313730593116609 : Int) * 9083074098229556462818662090083924005823520967775313044105794382059216591476679901063023748612904989924544492344205270352546917234361171722412109375 * (56745948548016283582464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G018082F02LogY) * q11EdgeS001G018082F02LogP6) / ((1 : Rat) - (q11EdgeS001G018082F02LogY ^ 2))) = N3.frac (88190408158696477782117769717069368036588184039692764566888485614325524479961458915406868070009399651509305437760219150774313730593116609) (8899439645890826107149609814972535750482555173112006208408004415581783454735780172315891058904936527227054143107023027884523520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8899439645890826107149609814972535750482555173112006208408004415581783454735780172315891058904936527227054143107023027884523520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4449719822945413053574804907486267875241277586556003104204002207790891727367890086157945529452468263613527071553511513942261760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (88190408158696477782117769717069368036588184039692764566888485614325524479961458915406868070009399651509305437760219150774313730593116609 : Int) * (4449719822945413053574804907486267875241277586556003104204002207790891727367890086157945529452468263613527071553511513942261760000000000000000000000 : Int) = (88190408158696477782117769717069368036588184039692764566888485614325524479961458915406868070009399651509305437760219150774313730593116609 : Int) * 1 * 8899439645890826107149609814972535750482555173112006208408004415581783454735780172315891058904936527227054143107023027884523520000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G018082F02LogY) * q11EdgeS001G018082F02LogP6) / ((1 : Rat) - (q11EdgeS001G018082F02LogY ^ 2)))) = N3.frac (88190408158696477782117769717069368036588184039692764566888485614325524479961458915406868070009399651509305437760219150774313730593116609) (4449719822945413053574804907486267875241277586556003104204002207790891727367890086157945529452468263613527071553511513942261760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G018082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G018082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G018082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G018082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((825762232825 : Int) * 137438953472 - (103220279103 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G018082F02LogUp - q11EdgeS001G018082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825762232824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (103220279103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (825762232824 : Int) = (1 : Int) * 1099511627776 * (103220279103 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G018082F02LogUp - q11EdgeS001G018082F02LogDown) / q11EdgeS001G018082F02LogDown) = N3.frac (1) (825762232824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4449719822945413053574804907486267875241277586556003104204002207790891727367890086157945529452468263613527071553511513942261760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18688823256370734825014180611442325076013365863535213037656809272721745254945138361863371223700366707176813700524748358557499392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2828861631007253842464871583659519971675547162746442183439475017545725128271382916566273999404675800143316377169000426042556904 : Int) * 4449719822945413053574804907486267875241277586556003104204002207790891727367890086157945529452468263613527071553511513942261760000000000000000000000 - (88190408158696477782117769717069368036588184039692764566888485614325524479961458915406868070009399651509305437760219150774313730593116609 : Int) * 9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625) * (18688823256370734825014180611442325076013365863535213037656809272721745254945138361863371223700366707176813700524748358557499392000000000000000000000 : Int) = (-5350881219123568112964346958054773148296181569597484513899713942440856982008156163692266302237413623892169054876895047906829136368188467685814307473 : Int) * 9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625 * 4449719822945413053574804907486267875241277586556003104204002207790891727367890086157945529452468263613527071553511513942261760000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082F02LogY) * q11EdgeS001G018082F02LogP6) / ((1 : Rat) - (q11EdgeS001G018082F02LogY ^ 2))))) = N3.frac (-5350881219123568112964346958054773148296181569597484513899713942440856982008156163692266302237413623892169054876895047906829136368188467685814307473) (18688823256370734825014180611442325076013365863535213037656809272721745254945138361863371223700366707176813700524748358557499392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G018082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18688823256370734825014180611442325076013365863535213037656809272721745254945138361863371223700366707176813700524748358557499392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18688823256370734825014180611442325076013365863535213037656809272721745254945138361863371223700366707176813700524748358557499392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5350881219123568112964346958054773148296181569597484513899713942440856982008156163692266302237413623892169054876895047906829136368188467685814307473 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 18688823256370734825014180611442325076013365863535213037656809272721745254945138361863371223700366707176813700524748358557499392000000000000000000000) * (18688823256370734825014180611442325076013365863535213037656809272721745254945138361863371223700366707176813700524748358557499392000000000000000000000 : Int) = (59419644521558985884108199936385957216547544210182015191279793142712558963065524310107345489735187679003480632376006087154443695207093616510332564847 : Int) * 18688823256370734825014180611442325076013365863535213037656809272721745254945138361863371223700366707176813700524748358557499392000000000000000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082F02LogY) * q11EdgeS001G018082F02LogP6) / ((1 : Rat) - (q11EdgeS001G018082F02LogY ^ 2))))) + ((q11EdgeS001G018082F02LogK : Rat) * L2.lo)) = N3.frac (59419644521558985884108199936385957216547544210182015191279793142712558963065524310107345489735187679003480632376006087154443695207093616510332564847) (18688823256370734825014180611442325076013365863535213037656809272721745254945138361863371223700366707176813700524748358557499392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4449719822945413053574804907486267875241277586556003104204002207790891727367890086157945529452468263613527071553511513942261760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2828861631007253842464871583659519971675547162746442183439475017545725128271382916566273999404675800143316377169000426042556904 : Int) * 4449719822945413053574804907486267875241277586556003104204002207790891727367890086157945529452468263613527071553511513942261760000000000000000000000 + (88190408158696477782117769717069368036588184039692764566888485614325524479961458915406868070009399651509305437760219150774313730593116609 : Int) * 9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625) * (93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 : Int) = (-26754406091913843422156482723424919413363994390450718839831473600394968514239108790302950236739979660520450489021084411148216477508421161744160639787 : Int) * 9880259508160458404149444502434009131845480773681257245322456194964633547297742433782361330274991001726839853193759918212890625 * 4449719822945413053574804907486267875241277586556003104204002207790891727367890086157945529452468263613527071553511513942261760000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F02LogY) * q11EdgeS001G018082F02LogP6) / ((1 : Rat) - (q11EdgeS001G018082F02LogY ^ 2))))) = N3.frac (-26754406091913843422156482723424919413363994390450718839831473600394968514239108790302950236739979660520450489021084411148216477508421161744160639787) (93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825762232824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26754406091913843422156482723424919413363994390450718839831473600394968514239108790302950236739979660520450489021084411148216477508421161744160639787 : Int) * 825762232824 + (1 : Int) * 93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000) * (93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 : Int) = (-26754406091800682378253703486181745507138604892798874327702519527336773852021066921070234842266041827199954112916788259961825437508421161744160639787 : Int) * 93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 * 825762232824 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F02LogY) * q11EdgeS001G018082F02LogP6) / ((1 : Rat) - (q11EdgeS001G018082F02LogY ^ 2))))) + ((q11EdgeS001G018082F02LogUp - q11EdgeS001G018082F02LogDown) / q11EdgeS001G018082F02LogDown)) = N3.frac (-26754406091800682378253703486181745507138604892798874327702519527336773852021066921070234842266041827199954112916788259961825437508421161744160639787) (93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G018082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-26754406091800682378253703486181745507138604892798874327702519527336773852021066921070234842266041827199954112916788259961825437508421161744160639787 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000) * (93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 : Int) = (297098222611612087607576251567431174687705378521384682325095350045018686199288755679745867748970593146324878603940226583023959062881107968200511206613 : Int) * 93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F02LogY) * q11EdgeS001G018082F02LogP6) / ((1 : Rat) - (q11EdgeS001G018082F02LogY ^ 2))))) + ((q11EdgeS001G018082F02LogUp - q11EdgeS001G018082F02LogDown) / q11EdgeS001G018082F02LogDown)) + ((q11EdgeS001G018082F02LogK : Rat) * L2.hi)) = N3.frac (297098222611612087607576251567431174687705378521384682325095350045018686199288755679745867748970593146324878603940226583023959062881107968200511206613) (93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18688823256370734825014180611442325076013365863535213037656809272721745254945138361863371223700366707176813700524748358557499392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495810794160 : Int) * 18688823256370734825014180611442325076013365863535213037656809272721745254945138361863371223700366707176813700524748358557499392000000000000000000000 ≤ (59419644521558985884108199936385957216547544210182015191279793142712558963065524310107345489735187679003480632376006087154443695207093616510332564847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1345506620022045617114662738917571252884521908168949795392073167577493136353633774278151626975093703643331309818529657654760991294467098026046390272 rfl
  have hInt115 : (59419644521558985884108199936385957216547544210182015191279793142712558963065524310107345489735187679003480632376006087154443695207093616510332564847 : Int) * 1099511627776 < ((3495810794160 : Int)+1) * 18688823256370734825014180611442325076013365863535213037656809272721745254945138361863371223700366707176813700524748358557499392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17343316636348689207899517872524753823128843955366263242264736105144252118591504587585219596725273003533482390706218700902738400705532901973953609727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082F02LogY) * q11EdgeS001G018082F02LogP6) / ((1 : Rat) - (q11EdgeS001G018082F02LogY ^ 2))))) + ((q11EdgeS001G018082F02LogK : Rat) * L2.lo))) = N3.frac (3495810794160) 1099511627776 := root129_rdn_cert (3495810794160 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495810794205 : Int)-1) * 93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 < (297098222611612087607576251567431174687705378521384682325095350045018686199288755679745867748970593146324878603940226583023959062881107968200511206613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92196228404163426704258538133603244736623227281315828097230981363263514719647888375986386962809580516069083276253090897558942634548122338389485682687 rfl
  have hInt119 : (297098222611612087607576251567431174687705378521384682325095350045018686199288755679745867748970593146324878603940226583023959062881107968200511206613 : Int) * 1099511627776 ≤ (3495810794205 : Int) * 93444116281853674125070903057211625380066829317676065188284046363608726274725691809316856118501833535884068502623741792787496960000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1247887877690247420812364923608380643443602036360237091053065000345211555077803433330469155692253019814985226370650895228554325451877661610514317312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F02LogY) * q11EdgeS001G018082F02LogP6) / ((1 : Rat) - (q11EdgeS001G018082F02LogY ^ 2))))) + ((q11EdgeS001G018082F02LogUp - q11EdgeS001G018082F02LogDown) / q11EdgeS001G018082F02LogDown)) + ((q11EdgeS001G018082F02LogK : Rat) * L2.hi))) = N3.frac (3495810794205) 1099511627776 := root129_rup_cert (3495810794205 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G018082F02LogPositive.lo = N3.frac (218488174635) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G018082F02LogPositive.hi = N3.frac (3495810794205) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495810794160 : Int) * 68719476736 = (218488174635 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082F02LogY) * q11EdgeS001G018082F02LogP6) / ((1 : Rat) - (q11EdgeS001G018082F02LogY ^ 2))))) + ((q11EdgeS001G018082F02LogK : Rat) * L2.lo))) = q11EdgeS001G018082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495810794205 : Int) * 1099511627776 = (3495810794205 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G018082F02LogY * q11EdgeS001G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F02LogY) * q11EdgeS001G018082F02LogP6) / ((1 : Rat) - (q11EdgeS001G018082F02LogY ^ 2))))) + ((q11EdgeS001G018082F02LogUp - q11EdgeS001G018082F02LogDown) / q11EdgeS001G018082F02LogDown)) + ((q11EdgeS001G018082F02LogK : Rat) * L2.hi))) = q11EdgeS001G018082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G018082F02LogValue : QI := ⟨((218488174635 : Rat) / 68719476736), ((3495810794205 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082F02LogValue_exact : logI q11EdgeS001G018082F02LogArgument = q11EdgeS001G018082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082F02LogArgument q11EdgeS001G018082F02LogK q11EdgeS001G018082F02LogPositive q11EdgeS001G018082F02LogValue q11EdgeS001G018082F02LogK_exact q11EdgeS001G018082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F02LogArgument = N3.frac (603245964920042417109727605540357935636929241) (25100897936830131506501887017488256025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt7 : (0 : Int) * 25100897936830131506501887017488256025000000 < (603245964920042417109727605540357935636929241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603245964920042417109727605540357935636929240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082F02LogPositive.lo = N3.frac (218488174635) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G018082F02LogPositive.hi = N3.frac (3495810794205) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G018082F02LogValue.lo = N3.frac (218488174635) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G018082F02LogValue.hi = N3.frac (3495810794205) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (218488174635 : Int) * 68719476736 = (218488174635 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G018082F02LogPositive.lo = q11EdgeS001G018082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3495810794205 : Int) * 1099511627776 = (3495810794205 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G018082F02LogPositive.hi = q11EdgeS001G018082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082F02AtanMagnitude : Rat := ((24555685123459290856421 : Rat) / 514094385850000000000)
def q11EdgeS001G018082F02AtanReduced : Rat := ((514094385850000000000 : Rat) / 24555685123459290856421)
def q11EdgeS001G018082F02AtanRatio : Rat := ((514094385850000000000 : Rat) / 24555685123459290856421)
def q11EdgeS001G018082F02AtanDown : Rat := ((23019221503 : Rat) / 1099511627776)
def q11EdgeS001G018082F02AtanUp : Rat := ((44959417 : Rat) / 2147483648)
def q11EdgeS001G018082F02AtanIndex : Nat := 0
theorem q11EdgeS001G018082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082F02AtanArgument = q11EdgeS001G018082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082F02AtanArgument = N3.frac (24555685123459290856421) (514094385850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (0 : Int) * 514094385850000000000 ≤ (24555685123459290856421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24555685123459290856421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082F02AtanMagnitude = N3.frac (24555685123459290856421) (514094385850000000000) := rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24555685123459290856421 : Int) * 514094385850000000000 = (24555685123459290856421 : Int) * 514094385850000000000 := rfl
  have hBridge11 : q11EdgeS001G018082F02AtanArgument = q11EdgeS001G018082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082F02AtanMagnitude = q11EdgeS001G018082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G018082F02AtanMagnitude = N3.frac (24555685123459290856421) (514094385850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (1 : Int) * 514094385850000000000 < (24555685123459290856421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24041590737609290856420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24555685123459290856421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24555685123459290856421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 514094385850000000000 * (24555685123459290856421 : Int) = (514094385850000000000 : Int) * 1 * (24555685123459290856421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082F02AtanMagnitude) = N3.frac (514094385850000000000) (24555685123459290856421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082F02AtanReduced = N3.frac (514094385850000000000) (24555685123459290856421) := rfl
  have hInt14 : (24555685123459290856421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24555685123459290856421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514094385850000000000 : Int) * 24555685123459290856421 = (514094385850000000000 : Int) * 24555685123459290856421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082F02AtanMagnitude) = q11EdgeS001G018082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082F02AtanIndex_exact : atIdx q11EdgeS001G018082F02AtanReduced = q11EdgeS001G018082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G018082F02AtanReduced = N3.frac (514094385850000000000) (24555685123459290856421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24555685123459290856421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24555685123459290856420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (514094385850000000000 : Int) * 8 < (1 : Int) * 24555685123459290856421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20442930036659290856420 rfl
  have hBridge13 : q11EdgeS001G018082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082F02AtanIndex]
theorem q11EdgeS001G018082F02AtanRatio_exact : (q11EdgeS001G018082F02AtanReduced - (q11EdgeS001G018082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082F02AtanReduced * ((q11EdgeS001G018082F02AtanIndex : Rat) / 4)) = q11EdgeS001G018082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G018082F02AtanReduced = N3.frac (514094385850000000000) (24555685123459290856421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24555685123459290856421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24555685123459290856421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((514094385850000000000 : Int) * 1 - (0 : Int) * 24555685123459290856421) * (24555685123459290856421 : Int) = (514094385850000000000 : Int) * 24555685123459290856421 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082F02AtanReduced - ((q11EdgeS001G018082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (514094385850000000000) (24555685123459290856421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24555685123459290856421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514094385850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24555685123459290856421 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082F02AtanReduced * ((q11EdgeS001G018082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082F02AtanReduced * ((q11EdgeS001G018082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24555685123459290856421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24555685123459290856421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (514094385850000000000 : Int) * 1 * (24555685123459290856421 : Int) = (514094385850000000000 : Int) * 24555685123459290856421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082F02AtanReduced - ((q11EdgeS001G018082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082F02AtanReduced * ((q11EdgeS001G018082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (514094385850000000000) (24555685123459290856421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082F02AtanRatio = N3.frac (514094385850000000000) (24555685123459290856421) := rfl
  have hInt35 : (24555685123459290856421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24555685123459290856421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (514094385850000000000 : Int) * 24555685123459290856421 = (514094385850000000000 : Int) * 24555685123459290856421 := rfl
  have hBridge38 : ((q11EdgeS001G018082F02AtanReduced - ((q11EdgeS001G018082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082F02AtanReduced * ((q11EdgeS001G018082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082F02AtanDown_exact : rdn q11EdgeS001G018082F02AtanRatio = q11EdgeS001G018082F02AtanDown := by
  have hBridge1 : q11EdgeS001G018082F02AtanRatio = N3.frac (514094385850000000000) (24555685123459290856421) := rfl
  have hInt2 : 0 < (24555685123459290856421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23019221503 : Int) * 24555685123459290856421 ≤ (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1605203542342431179237 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 < ((23019221503 : Int)+1) * 24555685123459290856421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22950481581116859677183 rfl
  have hBridge5 : (rdn q11EdgeS001G018082F02AtanRatio) = N3.frac (23019221503) 1099511627776 := root129_rdn_cert (23019221503 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23019221503 : Int) * 1099511627776 = (23019221503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082F02AtanRatio) = q11EdgeS001G018082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082F02AtanUp_exact : rup q11EdgeS001G018082F02AtanRatio = q11EdgeS001G018082F02AtanUp := by
  have hBridge1 : q11EdgeS001G018082F02AtanRatio = N3.frac (514094385850000000000) (24555685123459290856421) := rfl
  have hInt2 : 0 < (24555685123459290856421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23019221504 : Int)-1) * 24555685123459290856421 < (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1605203542342431179236 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 ≤ (23019221504 : Int) * 24555685123459290856421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22950481581116859677184 rfl
  have hBridge5 : (rup q11EdgeS001G018082F02AtanRatio) = N3.frac (23019221504) 1099511627776 := root129_rup_cert (23019221504 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082F02AtanUp = N3.frac (44959417) (2147483648) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23019221504 : Int) * 2147483648 = (44959417 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082F02AtanRatio) = q11EdgeS001G018082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082F02AtanH0 : Rat := ((8946188911592105482467822647480531718368789947028878315336279675417448742077743868122448457862445960214480681768117276555973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G018082F02AtanH1 : Rat := ((2466416425637048258854639829554593557666321693253288104823477153856297070066253746519939200471912763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G018082F02AtanH2 : Rat := ((1224041805089454403775035570841526879026616295684811810190297874568687100613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G018082F02AtanH3 : Rat := ((144639354268179051835562160688954110926228659357759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G018082F02AtanH4 : Rat := ((13293415054733483323556855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G018082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082F02AtanP1 : Rat := ((529884558604177579009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G018082F02AtanP2 : Rat := ((280777645447144103178418633021176437422081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G018082F02AtanP3 : Rat := ((148779738723680223541105648028877752859243653515906487658697729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G018082F02AtanP4 : Rat := ((78836086182842161732084646214842598731036993199299313310449913572437312588946370561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G018082F02AtanP5 : Rat := ((41774024729076221741664640568201171096910775006379708642382725785532944366650149121827473177682369154049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G018082F02AtanP6 : Rat := ((22135410654686552632167327032617938365844890883103096056378149617039916454466616292307810712727627785862106160418744189757441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G018082F02AtanH6_exact : hsum (-q11EdgeS001G018082F02AtanDown ^ 2) 6 0 = q11EdgeS001G018082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge8 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (-529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082F02AtanH5_exact : hsum (-q11EdgeS001G018082F02AtanDown ^ 2) 5 1 = q11EdgeS001G018082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge8 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (-529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-529884558604177579009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH6)) = q11EdgeS001G018082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F02AtanDown ^ 2) 5 0 q11EdgeS001G018082F02AtanH6 q11EdgeS001G018082F02AtanH5 q11EdgeS001G018082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_33443db7f54a3cde : q11EdgeS001G018082F02AtanH4 = N3.frac (13293415054733483323556855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanH4_exact : hsum (-q11EdgeS001G018082F02AtanDown ^ 2) 4 2 = q11EdgeS001G018082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge8 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (-529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F02AtanH4 = N3.frac (13293415054733483323556855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33443db7f54a3cde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-529884558604177579009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-529884558604177579009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH5) = N3.frac (-529884558604177579009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-529884558604177579009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293415054733483323556855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH5)) = N3.frac (13293415054733483323556855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293415054733483323556855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293415054733483323556855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH5)) = q11EdgeS001G018082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F02AtanDown ^ 2) 4 1 q11EdgeS001G018082F02AtanH5 q11EdgeS001G018082F02AtanH4 q11EdgeS001G018082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4ce4233969781b7e : q11EdgeS001G018082F02AtanH3 = N3.frac (144639354268179051835562160688954110926228659357759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanH3_exact : hsum (-q11EdgeS001G018082F02AtanDown ^ 2) 3 3 = q11EdgeS001G018082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge8 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (-529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F02AtanH3 = N3.frac (144639354268179051835562160688954110926228659357759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ce4233969781b7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F02AtanH4 = N3.frac (13293415054733483323556855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33443db7f54a3cde
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-529884558604177579009 : Int) * (13293415054733483323556855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7043975368619580943233964279701145672666056695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH4) = N3.frac (-7043975368619580943233964279701145672666056695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7043975368619580943233964279701145672666056695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144639354268179051835562160688954110926228659357759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH4)) = N3.frac (144639354268179051835562160688954110926228659357759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144639354268179051835562160688954110926228659357759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144639354268179051835562160688954110926228659357759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH4)) = q11EdgeS001G018082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F02AtanDown ^ 2) 3 2 q11EdgeS001G018082F02AtanH4 q11EdgeS001G018082F02AtanH3 q11EdgeS001G018082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_712d29438efabddd : q11EdgeS001G018082F02AtanH2 = N3.frac (1224041805089454403775035570841526879026616295684811810190297874568687100613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanH2_exact : hsum (-q11EdgeS001G018082F02AtanDown ^ 2) 2 4 = q11EdgeS001G018082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge8 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (-529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F02AtanH2 = N3.frac (1224041805089454403775035570841526879026616295684811810190297874568687100613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_712d29438efabddd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F02AtanH3 = N3.frac (144639354268179051835562160688954110926228659357759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ce4233969781b7e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-529884558604177579009 : Int) * (144639354268179051835562160688954110926228659357759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-76642160393187325237919434663130488366008969998425557595044585419680831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH3) = N3.frac (-76642160393187325237919434663130488366008969998425557595044585419680831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-76642160393187325237919434663130488366008969998425557595044585419680831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224041805089454403775035570841526879026616295684811810190297874568687100613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH3)) = N3.frac (1224041805089454403775035570841526879026616295684811810190297874568687100613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224041805089454403775035570841526879026616295684811810190297874568687100613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224041805089454403775035570841526879026616295684811810190297874568687100613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH3)) = q11EdgeS001G018082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F02AtanDown ^ 2) 2 3 q11EdgeS001G018082F02AtanH3 q11EdgeS001G018082F02AtanH2 q11EdgeS001G018082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_406a524c1baf169a : q11EdgeS001G018082F02AtanH1 = N3.frac (2466416425637048258854639829554593557666321693253288104823477153856297070066253746519939200471912763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanH1_exact : hsum (-q11EdgeS001G018082F02AtanDown ^ 2) 1 5 = q11EdgeS001G018082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge8 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (-529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F02AtanH1 = N3.frac (2466416425637048258854639829554593557666321693253288104823477153856297070066253746519939200471912763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_406a524c1baf169a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F02AtanH2 = N3.frac (1224041805089454403775035570841526879026616295684811810190297874568687100613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_712d29438efabddd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-529884558604177579009 : Int) * (1224041805089454403775035570841526879026616295684811810190297874568687100613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-648600851602886311610241071239134699802030068645844465355903178366713210386088756582009939832517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH2) = N3.frac (-648600851602886311610241071239134699802030068645844465355903178366713210386088756582009939832517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-648600851602886311610241071239134699802030068645844465355903178366713210386088756582009939832517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466416425637048258854639829554593557666321693253288104823477153856297070066253746519939200471912763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH2)) = N3.frac (2466416425637048258854639829554593557666321693253288104823477153856297070066253746519939200471912763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466416425637048258854639829554593557666321693253288104823477153856297070066253746519939200471912763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466416425637048258854639829554593557666321693253288104823477153856297070066253746519939200471912763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH2)) = q11EdgeS001G018082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F02AtanDown ^ 2) 1 4 q11EdgeS001G018082F02AtanH2 q11EdgeS001G018082F02AtanH1 q11EdgeS001G018082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d4878b15ba4f4509 : q11EdgeS001G018082F02AtanH0 = N3.frac (8946188911592105482467822647480531718368789947028878315336279675417448742077743868122448457862445960214480681768117276555973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanH0_exact : hsum (-q11EdgeS001G018082F02AtanDown ^ 2) 0 6 = q11EdgeS001G018082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge8 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (-529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F02AtanH0 = N3.frac (8946188911592105482467822647480531718368789947028878315336279675417448742077743868122448457862445960214480681768117276555973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4878b15ba4f4509
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F02AtanH1 = N3.frac (2466416425637048258854639829554593557666321693253288104823477153856297070066253746519939200471912763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_406a524c1baf169a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-529884558604177579009 : Int) * (2466416425637048258854639829554593557666321693253288104823477153856297070066253746519939200471912763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1306915979032780689937283509904426183640625124381156621954994995895268210610871269272691253231625710923809117452787991867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH1) = N3.frac (-1306915979032780689937283509904426183640625124381156621954994995895268210610871269272691253231625710923809117452787991867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1306915979032780689937283509904426183640625124381156621954994995895268210610871269272691253231625710923809117452787991867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946188911592105482467822647480531718368789947028878315336279675417448742077743868122448457862445960214480681768117276555973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH1)) = N3.frac (8946188911592105482467822647480531718368789947028878315336279675417448742077743868122448457862445960214480681768117276555973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946188911592105482467822647480531718368789947028878315336279675417448742077743868122448457862445960214480681768117276555973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946188911592105482467822647480531718368789947028878315336279675417448742077743868122448457862445960214480681768117276555973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082F02AtanDown ^ 2)) * q11EdgeS001G018082F02AtanH1)) = q11EdgeS001G018082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F02AtanDown ^ 2) 0 5 q11EdgeS001G018082F02AtanH1 q11EdgeS001G018082F02AtanH0 q11EdgeS001G018082F02AtanH1_exact hBridge33
theorem q11EdgeS001G018082F02AtanP0_exact : (q11EdgeS001G018082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G018082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9101767f25046b8f : q11EdgeS001G018082F02AtanP1 = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanP1_exact : (q11EdgeS001G018082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G018082F02AtanP1 = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9101767f25046b8f
  have hBridge2 : q11EdgeS001G018082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge10 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (529884558604177579009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F02AtanP0 * (q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (529884558604177579009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (529884558604177579009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F02AtanP0 * (q11EdgeS001G018082F02AtanDown ^ 2)) = q11EdgeS001G018082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F02AtanDown ^ 2) 0 q11EdgeS001G018082F02AtanP0 q11EdgeS001G018082F02AtanP1 q11EdgeS001G018082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eb2539c8eb26d615 : q11EdgeS001G018082F02AtanP2 = N3.frac (280777645447144103178418633021176437422081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanP2_exact : (q11EdgeS001G018082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G018082F02AtanP2 = N3.frac (280777645447144103178418633021176437422081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb2539c8eb26d615
  have hBridge2 : q11EdgeS001G018082F02AtanP1 = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9101767f25046b8f
  have hBridge3 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge10 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (529884558604177579009 : Int) * (529884558604177579009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (280777645447144103178418633021176437422081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F02AtanP1 * (q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (280777645447144103178418633021176437422081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280777645447144103178418633021176437422081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (280777645447144103178418633021176437422081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F02AtanP1 * (q11EdgeS001G018082F02AtanDown ^ 2)) = q11EdgeS001G018082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F02AtanDown ^ 2) 1 q11EdgeS001G018082F02AtanP1 q11EdgeS001G018082F02AtanP2 q11EdgeS001G018082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9227f6788c7481e7 : q11EdgeS001G018082F02AtanP3 = N3.frac (148779738723680223541105648028877752859243653515906487658697729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanP3_exact : (q11EdgeS001G018082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G018082F02AtanP3 = N3.frac (148779738723680223541105648028877752859243653515906487658697729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9227f6788c7481e7
  have hBridge2 : q11EdgeS001G018082F02AtanP2 = N3.frac (280777645447144103178418633021176437422081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb2539c8eb26d615
  have hBridge3 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge10 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (280777645447144103178418633021176437422081 : Int) * (529884558604177579009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (148779738723680223541105648028877752859243653515906487658697729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F02AtanP2 * (q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (148779738723680223541105648028877752859243653515906487658697729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148779738723680223541105648028877752859243653515906487658697729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (148779738723680223541105648028877752859243653515906487658697729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F02AtanP2 * (q11EdgeS001G018082F02AtanDown ^ 2)) = q11EdgeS001G018082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F02AtanDown ^ 2) 2 q11EdgeS001G018082F02AtanP2 q11EdgeS001G018082F02AtanP3 q11EdgeS001G018082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_299d4e62ea7c9dfd : q11EdgeS001G018082F02AtanP4 = N3.frac (78836086182842161732084646214842598731036993199299313310449913572437312588946370561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanP4_exact : (q11EdgeS001G018082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G018082F02AtanP4 = N3.frac (78836086182842161732084646214842598731036993199299313310449913572437312588946370561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_299d4e62ea7c9dfd
  have hBridge2 : q11EdgeS001G018082F02AtanP3 = N3.frac (148779738723680223541105648028877752859243653515906487658697729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9227f6788c7481e7
  have hBridge3 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge10 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148779738723680223541105648028877752859243653515906487658697729 : Int) * (529884558604177579009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (78836086182842161732084646214842598731036993199299313310449913572437312588946370561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F02AtanP3 * (q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (78836086182842161732084646214842598731036993199299313310449913572437312588946370561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78836086182842161732084646214842598731036993199299313310449913572437312588946370561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (78836086182842161732084646214842598731036993199299313310449913572437312588946370561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F02AtanP3 * (q11EdgeS001G018082F02AtanDown ^ 2)) = q11EdgeS001G018082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F02AtanDown ^ 2) 3 q11EdgeS001G018082F02AtanP3 q11EdgeS001G018082F02AtanP4 q11EdgeS001G018082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_29ca6c40f2243997 : q11EdgeS001G018082F02AtanP5 = N3.frac (41774024729076221741664640568201171096910775006379708642382725785532944366650149121827473177682369154049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanP5_exact : (q11EdgeS001G018082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G018082F02AtanP5 = N3.frac (41774024729076221741664640568201171096910775006379708642382725785532944366650149121827473177682369154049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29ca6c40f2243997
  have hBridge2 : q11EdgeS001G018082F02AtanP4 = N3.frac (78836086182842161732084646214842598731036993199299313310449913572437312588946370561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_299d4e62ea7c9dfd
  have hBridge3 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge10 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78836086182842161732084646214842598731036993199299313310449913572437312588946370561 : Int) * (529884558604177579009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (41774024729076221741664640568201171096910775006379708642382725785532944366650149121827473177682369154049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F02AtanP4 * (q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (41774024729076221741664640568201171096910775006379708642382725785532944366650149121827473177682369154049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41774024729076221741664640568201171096910775006379708642382725785532944366650149121827473177682369154049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (41774024729076221741664640568201171096910775006379708642382725785532944366650149121827473177682369154049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F02AtanP4 * (q11EdgeS001G018082F02AtanDown ^ 2)) = q11EdgeS001G018082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F02AtanDown ^ 2) 4 q11EdgeS001G018082F02AtanP4 q11EdgeS001G018082F02AtanP5 q11EdgeS001G018082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2f11a51ec6ad7c00 : q11EdgeS001G018082F02AtanP6 = N3.frac (22135410654686552632167327032617938365844890883103096056378149617039916454466616292307810712727627785862106160418744189757441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanP6_exact : (q11EdgeS001G018082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G018082F02AtanP6 = N3.frac (22135410654686552632167327032617938365844890883103096056378149617039916454466616292307810712727627785862106160418744189757441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2f11a51ec6ad7c00
  have hBridge2 : q11EdgeS001G018082F02AtanP5 = N3.frac (41774024729076221741664640568201171096910775006379708642382725785532944366650149121827473177682369154049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29ca6c40f2243997
  have hBridge3 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23019221503 : Int) * (23019221503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529884558604177579009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F02AtanDown ^ 2) = (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanDown) := pow_two q11EdgeS001G018082F02AtanDown
  have hBridge10 : (q11EdgeS001G018082F02AtanDown ^ 2) = N3.frac (529884558604177579009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41774024729076221741664640568201171096910775006379708642382725785532944366650149121827473177682369154049 : Int) * (529884558604177579009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22135410654686552632167327032617938365844890883103096056378149617039916454466616292307810712727627785862106160418744189757441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F02AtanP5 * (q11EdgeS001G018082F02AtanDown ^ 2)) = N3.frac (22135410654686552632167327032617938365844890883103096056378149617039916454466616292307810712727627785862106160418744189757441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22135410654686552632167327032617938365844890883103096056378149617039916454466616292307810712727627785862106160418744189757441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22135410654686552632167327032617938365844890883103096056378149617039916454466616292307810712727627785862106160418744189757441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F02AtanP5 * (q11EdgeS001G018082F02AtanDown ^ 2)) = q11EdgeS001G018082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F02AtanDown ^ 2) 5 q11EdgeS001G018082F02AtanP5 q11EdgeS001G018082F02AtanP6 q11EdgeS001G018082F02AtanP5_exact hBridge19
def q11EdgeS001G018082F02AtanSeries : QI := ⟨((3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977 : Rat) / (45045 * 2 ^ 520)), ((3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G018082F02AtanShifted : QI := ⟨((3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977 : Rat) / (45045 * 2 ^ 520)), ((3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G018082F02AtanPositive : QI := ⟨((4570543812859730881458496918195901733372276303875206377552471021340800554665161231334303266928726060136790790624373413907135249513748992384625940486798575283636120451556155557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4570543812862412979164825825365549304917399489962806842796355203031039188445013896039165446974176071238693121596235551529822518501412215595183443001006693846766565793828593499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G018082F02AtanValue : QI := ⟨((1704092966977 : Rat) / 1099511627776), ((1704092966979 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8720cc951a566f23 : q11EdgeS001G018082F02AtanSeries.lo = N3.frac (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e1ea07c747c78a3 : q11EdgeS001G018082F02AtanSeries.hi = N3.frac (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanSeries_exact : atser q11EdgeS001G018082F02AtanRatio = q11EdgeS001G018082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082F02AtanRatio q11EdgeS001G018082F02AtanDown q11EdgeS001G018082F02AtanUp q11EdgeS001G018082F02AtanH0 q11EdgeS001G018082F02AtanP6 q11EdgeS001G018082F02AtanSeries
    q11EdgeS001G018082F02AtanDown_exact q11EdgeS001G018082F02AtanUp_exact q11EdgeS001G018082F02AtanH0_exact q11EdgeS001G018082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F02AtanDown = N3.frac (23019221503) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082F02AtanUp = N3.frac (44959417) (2147483648) := rfl
  have hBridge6 : q11EdgeS001G018082F02AtanH0 = N3.frac (8946188911592105482467822647480531718368789947028878315336279675417448742077743868122448457862445960214480681768117276555973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4878b15ba4f4509
  have hBridge7 : q11EdgeS001G018082F02AtanP6 = N3.frac (22135410654686552632167327032617938365844890883103096056378149617039916454466616292307810712727627785862106160418744189757441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2f11a51ec6ad7c00
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23019221503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23019221503 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23019221503 : Int) * (8946188911592105482467822647480531718368789947028878315336279675417448742077743868122448457862445960214480681768117276555973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (205934304163621160487067492592474244505348389632737386678359303780391196585036302546810661778236405463544656201734745272323051464687419 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanH0) = N3.frac (205934304163621160487067492592474244505348389632737386678359303780391196585036302546810661778236405463544656201734745272323051464687419) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23019221503 : Int) * (22135410654686552632167327032617938365844890883103096056378149617039916454466616292307810712727627785862106160418744189757441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (509539920920096000075327383923272029214585392979015448106854401963916460057981454151542089853273565310497273520779923737120798221453823 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanP6) = N3.frac (509539920920096000075327383923272029214585392979015448106854401963916460057981454151542089853273565310497273520779923737120798221453823) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (509539920920096000075327383923272029214585392979015448106854401963916460057981454151542089853273565310497273520779923737120798221453823 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (509539920920096000075327383923272029214585392979015448106854401963916460057981454151542089853273565310497273520779923737120798221453823 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanP6) / (13 : Rat)) = N3.frac (509539920920096000075327383923272029214585392979015448106854401963916460057981454151542089853273565310497273520779923737120798221453823) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((205934304163621160487067492592474244505348389632737386678359303780391196585036302546810661778236405463544656201734745272323051464687419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (509539920920096000075327383923272029214585392979015448106854401963916460057981454151542089853273565310497273520779923737120798221453823 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanH0) - ((q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanP6) / (13 : Rat))) = N3.frac (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((205934304163621160487067492592474244505348389632737386678359303780391196585036302546810661778236405463544656201734745272323051464687419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (509539920920096000075327383923272029214585392979015448106854401963916460057981454151542089853273565310497273520779923737120798221453823 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3236470866821062687173128424554003677887936366159972492878056100567647204988647165502160438642458744612664395647204816076228767264271790736442398656594451893367 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanH0) + ((q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanP6) / (13 : Rat))) = N3.frac (3236470866821062687173128424554003677887936366159972492878056100567647204988647165502160438642458744612664395647204816076228767264271790736442398656594451893367) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44959417 : Int) * 1099511627776 - (23019221503 : Int) * 2147483648) * (1099511627776 : Int) = (1 : Int) * 2147483648 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G018082F02AtanUp - q11EdgeS001G018082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3236470866821062687173128424554003677887936366159972492878056100567647204988647165502160438642458744612664395647204816076228767264271790736442398656594451893367 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanH0) + ((q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G018082F02AtanUp - q11EdgeS001G018082F02AtanDown)) = N3.frac (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082F02AtanSeries.lo = N3.frac (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8720cc951a566f23
  have hBridge52 : q11EdgeS001G018082F02AtanSeries.hi = N3.frac (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e1ea07c747c78a3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanH0) - ((q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanP6) / (13 : Rat))) = q11EdgeS001G018082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanH0) + ((q11EdgeS001G018082F02AtanDown * q11EdgeS001G018082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G018082F02AtanUp - q11EdgeS001G018082F02AtanDown)) = q11EdgeS001G018082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9082590502c1e48d : q11EdgeS001G018082F02AtanShifted.lo = N3.frac (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_570dbf756320dfa1 : q11EdgeS001G018082F02AtanShifted.hi = N3.frac (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanShifted_exact : atanS q11EdgeS001G018082F02AtanReduced = q11EdgeS001G018082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082F02AtanReduced q11EdgeS001G018082F02AtanRatio q11EdgeS001G018082F02AtanIndex q11EdgeS001G018082F02AtanSeries q11EdgeS001G018082F02AtanShifted
    q11EdgeS001G018082F02AtanIndex_exact q11EdgeS001G018082F02AtanRatio_exact q11EdgeS001G018082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F02AtanSeries.lo = N3.frac (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8720cc951a566f23
  have hBridge5 : q11EdgeS001G018082F02AtanSeries.hi = N3.frac (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e1ea07c747c78a3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082F02AtanSeries.lo) = N3.frac (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082F02AtanSeries.hi) = N3.frac (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082F02AtanShifted.lo = N3.frac (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9082590502c1e48d
  have hBridge17 : q11EdgeS001G018082F02AtanShifted.hi = N3.frac (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_570dbf756320dfa1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082F02AtanSeries.lo) = q11EdgeS001G018082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082F02AtanSeries.hi) = q11EdgeS001G018082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0693845f155565c0 : q11EdgeS001G018082F02AtanPositive.lo = N3.frac (4570543812859730881458496918195901733372276303875206377552471021340800554665161231334303266928726060136790790624373413907135249513748992384625940486798575283636120451556155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6945a04c0a89b743 : q11EdgeS001G018082F02AtanPositive.hi = N3.frac (4570543812862412979164825825365549304917399489962806842796355203031039188445013896039165446974176071238693121596235551529822518501412215595183443001006693846766565793828593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F02AtanPositive_exact : atanP q11EdgeS001G018082F02AtanMagnitude = q11EdgeS001G018082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082F02AtanMagnitude q11EdgeS001G018082F02AtanReduced q11EdgeS001G018082F02AtanShifted q11EdgeS001G018082F02AtanPositive
    q11EdgeS001G018082F02AtanReduced_exact q11EdgeS001G018082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F02AtanMagnitude = N3.frac (24555685123459290856421) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (1 : Int) * 514094385850000000000 < (24555685123459290856421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24041590737609290856420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082F02AtanShifted.lo = N3.frac (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9082590502c1e48d
  have hBridge24 : q11EdgeS001G018082F02AtanShifted.hi = N3.frac (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_570dbf756320dfa1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3236470866961681850622112294616587725103969542402418096214399726058097930234972035477296781000777933025159391488099220188592528592597244800915939468216292871287 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4570543812859730881458496918195901733372276303875206377552471021340800554665161231334303266928726060136790790624373413907135249513748992384625940486798575283636120451556155557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082F02AtanShifted.hi) = N3.frac (4570543812859730881458496918195901733372276303875206377552471021340800554665161231334303266928726060136790790624373413907135249513748992384625940486798575283636120451556155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3236470866821062687169597312902027412607414347389384217715599023794302627933266664496550497574256933135394208964521630268627021158772785864944151524919776899977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4570543812862412979164825825365549304917399489962806842796355203031039188445013896039165446974176071238693121596235551529822518501412215595183443001006693846766565793828593499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082F02AtanShifted.lo) = N3.frac (4570543812862412979164825825365549304917399489962806842796355203031039188445013896039165446974176071238693121596235551529822518501412215595183443001006693846766565793828593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082F02AtanPositive.lo = N3.frac (4570543812859730881458496918195901733372276303875206377552471021340800554665161231334303266928726060136790790624373413907135249513748992384625940486798575283636120451556155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0693845f155565c0
  have hBridge46 : q11EdgeS001G018082F02AtanPositive.hi = N3.frac (4570543812862412979164825825365549304917399489962806842796355203031039188445013896039165446974176071238693121596235551529822518501412215595183443001006693846766565793828593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6945a04c0a89b743
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4570543812859730881458496918195901733372276303875206377552471021340800554665161231334303266928726060136790790624373413907135249513748992384625940486798575283636120451556155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4570543812859730881458496918195901733372276303875206377552471021340800554665161231334303266928726060136790790624373413907135249513748992384625940486798575283636120451556155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082F02AtanShifted.hi) = q11EdgeS001G018082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4570543812862412979164825825365549304917399489962806842796355203031039188445013896039165446974176071238693121596235551529822518501412215595183443001006693846766565793828593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4570543812862412979164825825365549304917399489962806842796355203031039188445013896039165446974176071238693121596235551529822518501412215595183443001006693846766565793828593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082F02AtanShifted.lo) = q11EdgeS001G018082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082F02AtanValue_exact : atanI q11EdgeS001G018082F02AtanArgument = q11EdgeS001G018082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082F02AtanArgument q11EdgeS001G018082F02AtanMagnitude q11EdgeS001G018082F02AtanPositive q11EdgeS001G018082F02AtanValue
    q11EdgeS001G018082F02AtanMagnitude_exact q11EdgeS001G018082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F02AtanArgument = N3.frac (24555685123459290856421) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (0 : Int) * 514094385850000000000 ≤ (24555685123459290856421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24555685123459290856421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082F02AtanPositive.lo = N3.frac (4570543812859730881458496918195901733372276303875206377552471021340800554665161231334303266928726060136790790624373413907135249513748992384625940486798575283636120451556155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0693845f155565c0
  have hBridge10 : q11EdgeS001G018082F02AtanPositive.hi = N3.frac (4570543812862412979164825825365549304917399489962806842796355203031039188445013896039165446974176071238693121596235551529822518501412215595183443001006693846766565793828593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6945a04c0a89b743
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1704092966977 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4570543812859730881458496918195901733372276303875206377552471021340800554665161231334303266928726060136790790624373413907135249513748992384625940486798575283636120451556155557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1208440367015212433500497220450352547050528400471795017006496439860646031227765769130829100346389200481953248660316160671154925642016320560943809070082176960112748749737951232 rfl
  have hInt13 : (4570543812859730881458496918195901733372276303875206377552471021340800554665161231334303266928726060136790790624373413907135249513748992384625940486798575283636120451556155557 : Int) * 1099511627776 < ((1704092966977 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1740557231638421777194385377421631529181444418808402051839000753657160905953205537363508925830017854695280565070202707301048900780171830040799861435186661439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G018082F02AtanPositive.lo) = N3.frac (1704092966977) 1099511627776 := root129_rdn_cert (1704092966977 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1704092966979 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4570543812862412979164825825365549304917399489962806842796355203031039188445013896039165446974176071238693121596235551529822518501412215595183443001006693846766565793828593499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1208440383301550962148012992402182240435500051429607387213014483510982097140952666149218443259885482345558426313607324716505313950732547805381147546771515065878453218101428223 rfl
  have hInt17 : (4570543812862412979164825825365549304917399489962806842796355203031039188445013896039165446974176071238693121596235551529822518501412215595183443001006693846766565793828593499 : Int) * 1099511627776 ≤ (1704092966979 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1740557215352083248546869605469801835796472767850589681632482710006824840040018640345119582916521572831675387416911543255698512471455602796362522958497323334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G018082F02AtanPositive.hi) = N3.frac (1704092966979) 1099511627776 := root129_rup_cert (1704092966979 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082F02AtanValue.lo = N3.frac (1704092966977) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G018082F02AtanValue.hi = N3.frac (1704092966979) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704092966977 : Int) * 1099511627776 = (1704092966977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082F02AtanPositive.lo) = q11EdgeS001G018082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704092966979 : Int) * 1099511627776 = (1704092966979 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082F02AtanPositive.hi) = q11EdgeS001G018082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082F02 : EV := ⟨⟨((3352804564037 : Rat) / 1099511627776), ((838201141037 : Rat) / 274877906944)⟩, ⟨((218488174635 : Rat) / 137438953472), ((3495810794205 : Rat) / 2199023255552)⟩, ⟨((1704092966977 : Rat) / 1099511627776), ((1704092966979 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G018082F02AtU_exact : edge q11EdgeS001G018082F02U q11EdgeS001G018082Y = q11EdgeS001G018082F02 := by
  refine q11Edge082_exact q11EdgeS001G018082F02U q11EdgeS001G018082Y q11EdgeS001G018082F02LogArgument q11EdgeS001G018082F02AtanArgument q11EdgeS001G018082F02LogValue q11EdgeS001G018082F02AtanValue q11EdgeS001G018082F02
    q11EdgeS001G018082F02LogArgument_exact q11EdgeS001G018082F02AtanArgument_exact q11EdgeS001G018082F02LogValue_exact q11EdgeS001G018082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F02U = N3.frac (24555685123459290856421) (5010079633781296645000) := rfl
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
  have hInt18 : (0 : Int) * 5010079633781296645000 ≤ (24555685123459290856421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24555685123459290856421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082F02LogValue.lo = N3.frac (218488174635) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G018082F02LogValue.hi = N3.frac (3495810794205) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (218488174635 : Int) * (137438953472 : Int) = (218488174635 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.lo) = N3.frac (218488174635) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3495810794205 : Int) * (2199023255552 : Int) = (3495810794205 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.hi) = N3.frac (3495810794205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082F02AtanValue.lo = N3.frac (1704092966977) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G018082F02AtanValue.hi = N3.frac (1704092966979) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((218488174635 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (81049221163 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.lo) - (1 : Rat)) = N3.frac (81049221163) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688580101678282429015984701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24555685123459290856421 : Int) * (81049221163 : Int) * (688580101678282429015984701440000 : Int) = (1990219154380241024249209307637623 : Int) * 5010079633781296645000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.lo) - (1 : Rat))) = N3.frac (1990219154380241024249209307637623) (688580101678282429015984701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (1704092966977 : Int) * (8607251270978530362699808768 : Int) = (1368850980139601790742890625 : Int) * 1002015926756259329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082F02AtanValue.lo) = N3.frac (1368850980139601790742890625) (8607251270978530362699808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688580101678282429015984701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688580101678282429015984701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1990219154380241024249209307637623 : Int) * 8607251270978530362699808768 + (1368850980139601790742890625 : Int) * 688580101678282429015984701440000) * (688580101678282429015984701440000 : Int) = (2099727232791409167508640557637623 : Int) * 688580101678282429015984701440000 * 8607251270978530362699808768 := rfl
  have hBridge57 : ((q11EdgeS001G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F02AtanValue.lo)) = N3.frac (2099727232791409167508640557637623) (688580101678282429015984701440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3495810794205 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296787538653 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.hi) - (1 : Rat)) = N3.frac (1296787538653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24555685123459290856421 : Int) * (1296787538653 : Int) * (11017281626852518864255755223040000 : Int) = (31843506471188862218543017010740913 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.hi) - (1 : Rat))) = N3.frac (31843506471188862218543017010740913) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (1704092966979 : Int) * (8607251270978530362699808768 : Int) = (1368850980141208335698671875 : Int) * 1002015926756259329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082F02AtanValue.hi) = N3.frac (1368850980141208335698671875) (8607251270978530362699808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31843506471188862218543017010740913 : Int) * 8607251270978530362699808768 + (1368850980141208335698671875 : Int) * 11017281626852518864255755223040000) * (11017281626852518864255755223040000 : Int) = (33595635725769608888237317010740913 : Int) * 11017281626852518864255755223040000 * 8607251270978530362699808768 := rfl
  have hBridge77 : ((q11EdgeS001G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F02AtanValue.hi)) = N3.frac (33595635725769608888237317010740913) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688580101678282429015984701440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3352804564037 : Int) * 688580101678282429015984701440000 ≤ (2099727232791409167508640557637623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71526588378444257234407756136448 rfl
  have hInt80 : (2099727232791409167508640557637623 : Int) * 1099511627776 < ((3352804564037 : Int)+1) * 688580101678282429015984701440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617053513299838171781576945303551 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F02AtanValue.lo))) = N3.frac (3352804564037) 1099511627776 := root129_rdn_cert (3352804564037 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11017281626852518864255755223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3352804564148 : Int)-1) * 11017281626852518864255755223040000 < (33595635725769608888237317010740913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6471216936577237745729756083519487 rfl
  have hInt84 : (33595635725769608888237317010740913 : Int) * 1099511627776 ≤ (3352804564148 : Int) * 11017281626852518864255755223040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4546064690275281118525999139520512 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F02AtanValue.hi))) = N3.frac (3352804564148) 1099511627776 := root129_rup_cert (3352804564148 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082F02.g.lo = N3.frac (3352804564037) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3352804564037 : Int) * 1099511627776 = (3352804564037 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F02AtanValue.lo))) = q11EdgeS001G018082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082F02.g.hi = N3.frac (838201141037) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3352804564148 : Int) * 274877906944 = (838201141037 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F02AtanValue.hi))) = q11EdgeS001G018082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082F02.l.lo = N3.frac (218488174635) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (218488174635 : Int) * 137438953472 = (218488174635 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.lo) = q11EdgeS001G018082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082F02.l.hi = N3.frac (3495810794205) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3495810794205 : Int) * 2199023255552 = (3495810794205 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F02LogValue.hi) = q11EdgeS001G018082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082F02.a.lo = N3.frac (1704092966977) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1704092966977 : Int) * 1099511627776 = (1704092966977 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G018082F02AtanValue.lo = q11EdgeS001G018082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082F02.a.hi = N3.frac (1704092966979) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1704092966979 : Int) * 1099511627776 = (1704092966979 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G018082F02AtanValue.hi = q11EdgeS001G018082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082F02_exact : edge (q11EdgeS001G018082X + frequencyEdge 2) q11EdgeS001G018082Y = q11EdgeS001G018082F02 := by
  rw [q11EdgeS001G018082F02U_exact]
  exact q11EdgeS001G018082F02AtU_exact

end Li2Lean.P0.Q11Data
end
