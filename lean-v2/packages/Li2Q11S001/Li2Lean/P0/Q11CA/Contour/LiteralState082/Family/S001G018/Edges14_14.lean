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
def q11EdgeS001G018082E0U : Rat := ((12030486039006049243921 : Rat) / 5010079633781296645000)
def q11EdgeS001G018082E0LogArgument : Rat := ((144996887372281948890298728831190015755454241 : Rat) / 25100897936830131506501887017488256025000000)
def q11EdgeS001G018082E0AtanArgument : Rat := ((12030486039006049243921 : Rat) / 514094385850000000000)
theorem q11EdgeS001G018082E0U_exact : q11EdgeS001G018082X = q11EdgeS001G018082E0U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082E0U = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030486039006049243921 : Int) * 5010079633781296645000 = (12030486039006049243921 : Int) * 5010079633781296645000 := rfl
  have hBridge6 : q11EdgeS001G018082X = q11EdgeS001G018082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G018082E0LogArgument_exact : q11EdgeS001G018082E0U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082E0LogArgument := by
  have hBridge1 : q11EdgeS001G018082E0U = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hInt2 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030486039006049243921 : Int) * (12030486039006049243921 : Int) * (25100897936830131506501887017488256025000000 : Int) = (144732594334719460210076228831190015755454241 : Int) * 5010079633781296645000 * 5010079633781296645000 := rfl
  have hBridge6 : (q11EdgeS001G018082E0U * q11EdgeS001G018082E0U) = N3.frac (144732594334719460210076228831190015755454241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0U ^ 2) = (q11EdgeS001G018082E0U * q11EdgeS001G018082E0U) := pow_two q11EdgeS001G018082E0U
  have hBridge8 : (q11EdgeS001G018082E0U ^ 2) = N3.frac (144732594334719460210076228831190015755454241) (25100897936830131506501887017488256025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144732594334719460210076228831190015755454241 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 25100897936830131506501887017488256025000000) * (25100897936830131506501887017488256025000000 : Int) = (144996887372281948890298728831190015755454241 : Int) * 25100897936830131506501887017488256025000000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082E0U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (144996887372281948890298728831190015755454241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082E0LogArgument = N3.frac (144996887372281948890298728831190015755454241) (25100897936830131506501887017488256025000000) := rfl
  have hInt23 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144996887372281948890298728831190015755454241 : Int) * 25100897936830131506501887017488256025000000 = (144996887372281948890298728831190015755454241 : Int) * 25100897936830131506501887017488256025000000 := rfl
  have hBridge26 : ((q11EdgeS001G018082E0U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082E0AtanArgument_exact : q11EdgeS001G018082E0U / q11EdgeS001G018082Y = q11EdgeS001G018082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G018082E0U = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12030486039006049243921 : Int) * 1002015926756259329 * (514094385850000000000 : Int) = (12030486039006049243921 : Int) * 5010079633781296645000 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082E0U / q11EdgeS001G018082Y) = N3.frac (12030486039006049243921) (514094385850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082E0AtanArgument = N3.frac (12030486039006049243921) (514094385850000000000) := rfl
  have hInt10 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12030486039006049243921 : Int) * 514094385850000000000 = (12030486039006049243921 : Int) * 514094385850000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082E0U / q11EdgeS001G018082Y) = q11EdgeS001G018082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082E0LogK : Int := 3
def q11EdgeS001G018082E0LogDown : Rat := ((793924604103 : Rat) / 1099511627776)
def q11EdgeS001G018082E0LogUp : Rat := ((99240575513 : Rat) / 137438953472)
def q11EdgeS001G018082E0LogY : Rat := ((-305587023673 : Rat) / 1893436231879)
theorem q11EdgeS001G018082E0LogK_exact : logRed q11EdgeS001G018082E0LogArgument = q11EdgeS001G018082E0LogK := by
  have hBridge1 : q11EdgeS001G018082E0LogArgument = N3.frac (144996887372281948890298728831190015755454241) (25100897936830131506501887017488256025000000) := rfl
  have hInt2 : (25100897936830131506501887017488256025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5123269301240521025657668182251363956140639 : Int) * 144996887372281948890298728831190015755454241 + (29594881574330378310177171412090083109799389 : Int) * 25100897936830131506501887017488256025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082E0LogArgument.num = (144996887372281948890298728831190015755454241 : Int) ∧ q11EdgeS001G018082E0LogArgument.den = (25100897936830131506501887017488256025000000 : Nat) := N3.canonical hInt2 (-5123269301240521025657668182251363956140639) (29594881574330378310177171412090083109799389) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144996887372281948890298728831190015755454241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144996887372281948890298728831190015755454241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144996887372281948890298728831190015755454241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25100897936830131506501887017488256025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25100897936830131506501887017488256025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25100897936830131506501887017488256025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100403591747320526026007548069953024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144996887372281948890298728831190015755454241 : Int) * 1 * (100403591747320526026007548069953024100000000 : Int) = (144996887372281948890298728831190015755454241 : Int) * 25100897936830131506501887017488256025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082E0LogArgument / pow2z (2 : Int)) = N3.frac (144996887372281948890298728831190015755454241) (100403591747320526026007548069953024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100403591747320526026007548069953024100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100403591747320526026007548069953024099999999 rfl
  have hInt41 : (4 : Int) * 100403591747320526026007548069953024100000000 < (144996887372281948890298728831190015755454241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33376295127563742566865994213757950866362722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G018082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G018082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144996887372281948890298728831190015755454241 : Int) - (Nat.log2 25100897936830131506501887017488256025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G018082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G018082E0LogDown_exact : rdn (q11EdgeS001G018082E0LogArgument / pow2z q11EdgeS001G018082E0LogK) = q11EdgeS001G018082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G018082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G018082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E0LogArgument = N3.frac (144996887372281948890298728831190015755454241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200807183494641052052015096139906048200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144996887372281948890298728831190015755454241 : Int) * 1 * (200807183494641052052015096139906048200000000 : Int) = (144996887372281948890298728831190015755454241 : Int) * 25100897936830131506501887017488256025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E0LogArgument / pow2z q11EdgeS001G018082E0LogK) = N3.frac (144996887372281948890298728831190015755454241) (200807183494641052052015096139906048200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200807183494641052052015096139906048200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793924604103 : Int) * 200807183494641052052015096139906048200000000 ≤ (144996887372281948890298728831190015755454241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129691655506491225830963325638343107592598016 rfl
  have hInt18 : (144996887372281948890298728831190015755454241 : Int) * 1099511627776 < ((793924604103 : Int)+1) * 200807183494641052052015096139906048200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71115527988149826221051770501562940607401983 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082E0LogArgument / pow2z q11EdgeS001G018082E0LogK)) = N3.frac (793924604103) 1099511627776 := root129_rdn_cert (793924604103 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082E0LogDown = N3.frac (793924604103) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793924604103 : Int) * 1099511627776 = (793924604103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082E0LogArgument / pow2z q11EdgeS001G018082E0LogK)) = q11EdgeS001G018082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082E0LogUp_exact : rup (q11EdgeS001G018082E0LogArgument / pow2z q11EdgeS001G018082E0LogK) = q11EdgeS001G018082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G018082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G018082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E0LogArgument = N3.frac (144996887372281948890298728831190015755454241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200807183494641052052015096139906048200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144996887372281948890298728831190015755454241 : Int) * 1 * (200807183494641052052015096139906048200000000 : Int) = (144996887372281948890298728831190015755454241 : Int) * 25100897936830131506501887017488256025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E0LogArgument / pow2z q11EdgeS001G018082E0LogK) = N3.frac (144996887372281948890298728831190015755454241) (200807183494641052052015096139906048200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200807183494641052052015096139906048200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793924604104 : Int)-1) * 200807183494641052052015096139906048200000000 < (144996887372281948890298728831190015755454241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129691655506491225830963325638343107592598015 rfl
  have hInt18 : (144996887372281948890298728831190015755454241 : Int) * 1099511627776 ≤ (793924604104 : Int) * 200807183494641052052015096139906048200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71115527988149826221051770501562940607401984 rfl
  have hBridge19 : (rup (q11EdgeS001G018082E0LogArgument / pow2z q11EdgeS001G018082E0LogK)) = N3.frac (793924604104) 1099511627776 := root129_rup_cert (793924604104 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082E0LogUp = N3.frac (99240575513) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793924604104 : Int) * 137438953472 = (99240575513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082E0LogArgument / pow2z q11EdgeS001G018082E0LogK)) = q11EdgeS001G018082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082E0LogY_exact : logCoordinate q11EdgeS001G018082E0LogDown = q11EdgeS001G018082E0LogY := by
  have hBridge1 : q11EdgeS001G018082E0LogDown = N3.frac (793924604103) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((793924604103 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305587023673 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082E0LogDown - (1 : Rat)) = N3.frac (-305587023673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((793924604103 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893436231879 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082E0LogDown + (1 : Rat)) = N3.frac (1893436231879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305587023673 : Int) * 1099511627776 * (1893436231879 : Int) = (-305587023673 : Int) * 1099511627776 * (1893436231879 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082E0LogDown - (1 : Rat)) / (q11EdgeS001G018082E0LogDown + (1 : Rat))) = N3.frac (-305587023673) (1893436231879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082E0LogDown = ((q11EdgeS001G018082E0LogDown - (1 : Rat)) / (q11EdgeS001G018082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082E0LogDown = N3.frac (-305587023673) (1893436231879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt23 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305587023673 : Int) * 1893436231879 = (-305587023673 : Int) * 1893436231879 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082E0LogDown = q11EdgeS001G018082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082E0LogH0 : Rat := ((2070256272058064068995732373364349620242266808640562777385295422840990184409078135188286593077599240837500974139913683020532908 : Rat) / 2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465)
def q11EdgeS001G018082E0LogH1 : Rat := ((193842615377084814357486749407520004526268823793433696659292154176619677199851958899362569345490744867 : Rat) / 572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865)
def q11EdgeS001G018082E0LogH2 : Rat := ((32539242477905535027881951147980686791066622439345241314475359749507977420128 : Rat) / 159664122617108231279669438681599926742656127083399632922299420720380774058265)
def q11EdgeS001G018082E0LogH3 : Rat := ((1298769943951235740358811754647296653851137408781455 : Rat) / 8907092610161899973921687991763895811783149545360533)
def q11EdgeS001G018082E0LogH4 : Rat := ((40276559267449512776275412 : Rat) / 354924975655022479331193459)
def q11EdgeS001G018082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082E0LogP1 : Rat := ((93383429037322662410929 : Rat) / 3585100764192146255870641)
def q11EdgeS001G018082E0LogP2 : Rat := ((8720464818768677392076895320522172514858643041 : Rat) / 12852947489411111073480069252184553840956925750881)
def q11EdgeS001G018082E0LogP3 : Rat := ((814346907575953617164204406707735814073050762900182530356242468195089 : Rat) / 46079111866409301956614556618066356924287482563751697813073425893327784721)
def q11EdgeS001G018082E0LogP4 : Rat := ((76046506655382221432587980119655014662380645948631516684352842502080736027432418019857727681 : Rat) / 165198259165559383200340513487561073009415513907947959912867933949727914266779650758779165672276161)
def q11EdgeS001G018082E0LogP5 : Rat := ((7101483557789171238441653992484413404558931773356961369735438997523901114114300084456322343614633511808123000225649 : Rat) / 592252405177659174173919577984624638683054852370701287658167351110748502614485053632200208367610465392313677242003244089201)
def q11EdgeS001G018082E0LogP6 : Rat := ((663160885878518742757986508560960359295314016817373679306491865652599993323131249838531593516660723910283424969144195336068997717363717921 : Rat) / 2123284550397062543247797194187429099038725492287897099489341225177075021802241259006026140893358771359827759845280165341632013566809804529321047841)
theorem q11EdgeS001G018082E0LogH6_exact : hsum (q11EdgeS001G018082E0LogY ^ 2) 6 0 = q11EdgeS001G018082E0LogH6 := by
  have hBridge1 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt2 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge6 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge8 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082E0LogH5_exact : hsum (q11EdgeS001G018082E0LogY ^ 2) 5 1 = q11EdgeS001G018082E0LogH5 := by
  have hBridge1 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt2 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge6 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge8 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93383429037322662410929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3585100764192146255870641 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH6)) = q11EdgeS001G018082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082E0LogY ^ 2) 5 0 q11EdgeS001G018082E0LogH6 q11EdgeS001G018082E0LogH5 q11EdgeS001G018082E0LogH6_exact hBridge32
theorem q11EdgeS001G018082E0LogH4_exact : hsum (q11EdgeS001G018082E0LogY ^ 2) 4 2 = q11EdgeS001G018082E0LogH4 := by
  have hBridge1 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt2 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge6 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge8 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E0LogH4 = N3.frac (40276559267449512776275412) (354924975655022479331193459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39436108406113608814577051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93383429037322662410929 : Int) * (1 : Int) * (39436108406113608814577051 : Int) = (93383429037322662410929 : Int) * 3585100764192146255870641 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH5) = N3.frac (93383429037322662410929) (39436108406113608814577051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39436108406113608814577051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354924975655022479331193459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39436108406113608814577051 + (93383429037322662410929 : Int) * 9) * (354924975655022479331193459 : Int) = (40276559267449512776275412 : Int) * 9 * 39436108406113608814577051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH5)) = N3.frac (40276559267449512776275412) (354924975655022479331193459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354924975655022479331193459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354924975655022479331193459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40276559267449512776275412 : Int) * 354924975655022479331193459 = (40276559267449512776275412 : Int) * 354924975655022479331193459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH5)) = q11EdgeS001G018082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082E0LogY ^ 2) 4 1 q11EdgeS001G018082E0LogH5 q11EdgeS001G018082E0LogH4 q11EdgeS001G018082E0LogH5_exact hBridge32
theorem q11EdgeS001G018082E0LogH3_exact : hsum (q11EdgeS001G018082E0LogY ^ 2) 3 3 = q11EdgeS001G018082E0LogH3 := by
  have hBridge1 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt2 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge6 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge8 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E0LogH3 = N3.frac (1298769943951235740358811754647296653851137408781455) (8907092610161899973921687991763895811783149545360533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082E0LogH4 = N3.frac (40276559267449512776275412) (354924975655022479331193459) := rfl
  have hInt19 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354924975655022479331193459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1272441801451699996274526855966270830254735649337219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93383429037322662410929 : Int) * (40276559267449512776275412 : Int) * (1272441801451699996274526855966270830254735649337219 : Int) = (3761163214219392012040699811575117656628822777748 : Int) * 3585100764192146255870641 * 354924975655022479331193459 := rfl
  have hBridge23 : ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH4) = N3.frac (3761163214219392012040699811575117656628822777748) (1272441801451699996274526855966270830254735649337219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1272441801451699996274526855966270830254735649337219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8907092610161899973921687991763895811783149545360533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1272441801451699996274526855966270830254735649337219 + (3761163214219392012040699811575117656628822777748 : Int) * 7) * (8907092610161899973921687991763895811783149545360533 : Int) = (1298769943951235740358811754647296653851137408781455 : Int) * 7 * 1272441801451699996274526855966270830254735649337219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH4)) = N3.frac (1298769943951235740358811754647296653851137408781455) (8907092610161899973921687991763895811783149545360533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8907092610161899973921687991763895811783149545360533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8907092610161899973921687991763895811783149545360533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1298769943951235740358811754647296653851137408781455 : Int) * 8907092610161899973921687991763895811783149545360533 = (1298769943951235740358811754647296653851137408781455 : Int) * 8907092610161899973921687991763895811783149545360533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH4)) = q11EdgeS001G018082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082E0LogY ^ 2) 3 2 q11EdgeS001G018082E0LogH4 q11EdgeS001G018082E0LogH3 q11EdgeS001G018082E0LogH4_exact hBridge32
theorem q11EdgeS001G018082E0LogH2_exact : hsum (q11EdgeS001G018082E0LogY ^ 2) 2 4 = q11EdgeS001G018082E0LogH2 := by
  have hBridge1 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt2 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge6 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge8 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E0LogH2 = N3.frac (32539242477905535027881951147980686791066622439345241314475359749507977420128) (159664122617108231279669438681599926742656127083399632922299420720380774058265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082E0LogH3 = N3.frac (1298769943951235740358811754647296653851137408781455) (8907092610161899973921687991763895811783149545360533) := rfl
  have hInt19 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8907092610161899973921687991763895811783149545360533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31932824523421646255933887736319985348531225416679926584459884144076154811653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93383429037322662410929 : Int) * (1298769943951235740358811754647296653851137408781455 : Int) * (31932824523421646255933887736319985348531225416679926584459884144076154811653 : Int) = (121283590896777754389612682332140288507079404533062946003095121086364521695 : Int) * 3585100764192146255870641 * 8907092610161899973921687991763895811783149545360533 := rfl
  have hBridge23 : ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH3) = N3.frac (121283590896777754389612682332140288507079404533062946003095121086364521695) (31932824523421646255933887736319985348531225416679926584459884144076154811653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31932824523421646255933887736319985348531225416679926584459884144076154811653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159664122617108231279669438681599926742656127083399632922299420720380774058265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31932824523421646255933887736319985348531225416679926584459884144076154811653 + (121283590896777754389612682332140288507079404533062946003095121086364521695 : Int) * 5) * (159664122617108231279669438681599926742656127083399632922299420720380774058265 : Int) = (32539242477905535027881951147980686791066622439345241314475359749507977420128 : Int) * 5 * 31932824523421646255933887736319985348531225416679926584459884144076154811653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH3)) = N3.frac (32539242477905535027881951147980686791066622439345241314475359749507977420128) (159664122617108231279669438681599926742656127083399632922299420720380774058265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159664122617108231279669438681599926742656127083399632922299420720380774058265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159664122617108231279669438681599926742656127083399632922299420720380774058265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32539242477905535027881951147980686791066622439345241314475359749507977420128 : Int) * 159664122617108231279669438681599926742656127083399632922299420720380774058265 = (32539242477905535027881951147980686791066622439345241314475359749507977420128 : Int) * 159664122617108231279669438681599926742656127083399632922299420720380774058265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH3)) = q11EdgeS001G018082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082E0LogY ^ 2) 2 3 q11EdgeS001G018082E0LogH3 q11EdgeS001G018082E0LogH2 q11EdgeS001G018082E0LogH3_exact hBridge32
theorem q11EdgeS001G018082E0LogH1_exact : hsum (q11EdgeS001G018082E0LogY ^ 2) 1 5 = q11EdgeS001G018082E0LogH1 := by
  have hBridge1 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt2 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge6 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge8 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E0LogH1 = N3.frac (193842615377084814357486749407520004526268823793433696659292154176619677199851958899362569345490744867) (572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082E0LogH2 = N3.frac (32539242477905535027881951147980686791066622439345241314475359749507977420128) (159664122617108231279669438681599926742656127083399632922299420720380774058265) := rfl
  have hInt19 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159664122617108231279669438681599926742656127083399632922299420720380774058265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93383429037322662410929 : Int) * (32539242477905535027881951147980686791066622439345241314475359749507977420128 : Int) * (572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 : Int) = (3038626040863726761093456329386965200393905229753802959929690464683936221721462272972632994011778912 : Int) * 3585100764192146255870641 * 159664122617108231279669438681599926742656127083399632922299420720380774058265 := rfl
  have hBridge23 : ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH2) = N3.frac (3038626040863726761093456329386965200393905229753802959929690464683936221721462272972632994011778912) (572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 + (3038626040863726761093456329386965200393905229753802959929690464683936221721462272972632994011778912 : Int) * 3) * (572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 : Int) = (193842615377084814357486749407520004526268823793433696659292154176619677199851958899362569345490744867 : Int) * 3 * 572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH2)) = N3.frac (193842615377084814357486749407520004526268823793433696659292154176619677199851958899362569345490744867) (572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (193842615377084814357486749407520004526268823793433696659292154176619677199851958899362569345490744867 : Int) * 572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 = (193842615377084814357486749407520004526268823793433696659292154176619677199851958899362569345490744867 : Int) * 572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH2)) = q11EdgeS001G018082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082E0LogY ^ 2) 1 4 q11EdgeS001G018082E0LogH2 q11EdgeS001G018082E0LogH1 q11EdgeS001G018082E0LogH2_exact hBridge32
theorem q11EdgeS001G018082E0LogH0_exact : hsum (q11EdgeS001G018082E0LogY ^ 2) 0 6 = q11EdgeS001G018082E0LogH0 := by
  have hBridge1 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt2 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge6 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge8 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082E0LogH0 = N3.frac (2070256272058064068995732373364349620242266808640562777385295422840990184409078135188286593077599240837500974139913683020532908) (2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082E0LogH1 = N3.frac (193842615377084814357486749407520004526268823793433696659292154176619677199851958899362569345490744867) (572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865) := rfl
  have hInt19 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93383429037322662410929 : Int) * (193842615377084814357486749407520004526268823793433696659292154176619677199851958899362569345490744867 : Int) * (2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 : Int) = (18101688117475030483101035647625247205481745176082815649745551242246622849887424352712871083828978253134082496372442251451443 : Int) * 3585100764192146255870641 * 572411968008663262789179879234399117977624755691039681098087391135807222934391489879169809054436897865 := rfl
  have hBridge23 : ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH1) = N3.frac (18101688117475030483101035647625247205481745176082815649745551242246622849887424352712871083828978253134082496372442251451443) (2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 + (18101688117475030483101035647625247205481745176082815649745551242246622849887424352712871083828978253134082496372442251451443 : Int) * 1) * (2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 : Int) = (2070256272058064068995732373364349620242266808640562777385295422840990184409078135188286593077599240837500974139913683020532908 : Int) * 1 * 2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH1)) = N3.frac (2070256272058064068995732373364349620242266808640562777385295422840990184409078135188286593077599240837500974139913683020532908) (2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2070256272058064068995732373364349620242266808640562777385295422840990184409078135188286593077599240837500974139913683020532908 : Int) * 2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 = (2070256272058064068995732373364349620242266808640562777385295422840990184409078135188286593077599240837500974139913683020532908 : Int) * 2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082E0LogY ^ 2) * q11EdgeS001G018082E0LogH1)) = q11EdgeS001G018082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082E0LogY ^ 2) 0 5 q11EdgeS001G018082E0LogH1 q11EdgeS001G018082E0LogH0 q11EdgeS001G018082E0LogH1_exact hBridge32
theorem q11EdgeS001G018082E0LogP0_exact : (q11EdgeS001G018082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082E0LogP0 := by
  have hBridge1 : q11EdgeS001G018082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082E0LogP1_exact : (q11EdgeS001G018082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082E0LogP1 := by
  have hBridge1 : q11EdgeS001G018082E0LogP1 = N3.frac (93383429037322662410929) (3585100764192146255870641) := rfl
  have hBridge2 : q11EdgeS001G018082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt4 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge8 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge10 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93383429037322662410929 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1 * 3585100764192146255870641 := rfl
  have hBridge15 : (q11EdgeS001G018082E0LogP0 * (q11EdgeS001G018082E0LogY ^ 2)) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93383429037322662410929 : Int) * 3585100764192146255870641 = (93383429037322662410929 : Int) * 3585100764192146255870641 := rfl
  have hBridge19 : (q11EdgeS001G018082E0LogP0 * (q11EdgeS001G018082E0LogY ^ 2)) = q11EdgeS001G018082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E0LogY ^ 2) 0 q11EdgeS001G018082E0LogP0 q11EdgeS001G018082E0LogP1 q11EdgeS001G018082E0LogP0_exact hBridge19
theorem q11EdgeS001G018082E0LogP2_exact : (q11EdgeS001G018082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082E0LogP2 := by
  have hBridge1 : q11EdgeS001G018082E0LogP2 = N3.frac (8720464818768677392076895320522172514858643041) (12852947489411111073480069252184553840956925750881) := rfl
  have hBridge2 : q11EdgeS001G018082E0LogP1 = N3.frac (93383429037322662410929) (3585100764192146255870641) := rfl
  have hBridge3 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt4 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge8 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge10 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge9.trans hBridge8
  have hInt11 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12852947489411111073480069252184553840956925750881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93383429037322662410929 : Int) * (93383429037322662410929 : Int) * (12852947489411111073480069252184553840956925750881 : Int) = (8720464818768677392076895320522172514858643041 : Int) * 3585100764192146255870641 * 3585100764192146255870641 := rfl
  have hBridge15 : (q11EdgeS001G018082E0LogP1 * (q11EdgeS001G018082E0LogY ^ 2)) = N3.frac (8720464818768677392076895320522172514858643041) (12852947489411111073480069252184553840956925750881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12852947489411111073480069252184553840956925750881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12852947489411111073480069252184553840956925750881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8720464818768677392076895320522172514858643041 : Int) * 12852947489411111073480069252184553840956925750881 = (8720464818768677392076895320522172514858643041 : Int) * 12852947489411111073480069252184553840956925750881 := rfl
  have hBridge19 : (q11EdgeS001G018082E0LogP1 * (q11EdgeS001G018082E0LogY ^ 2)) = q11EdgeS001G018082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E0LogY ^ 2) 1 q11EdgeS001G018082E0LogP1 q11EdgeS001G018082E0LogP2 q11EdgeS001G018082E0LogP1_exact hBridge19
theorem q11EdgeS001G018082E0LogP3_exact : (q11EdgeS001G018082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082E0LogP3 := by
  have hBridge1 : q11EdgeS001G018082E0LogP3 = N3.frac (814346907575953617164204406707735814073050762900182530356242468195089) (46079111866409301956614556618066356924287482563751697813073425893327784721) := rfl
  have hBridge2 : q11EdgeS001G018082E0LogP2 = N3.frac (8720464818768677392076895320522172514858643041) (12852947489411111073480069252184553840956925750881) := rfl
  have hBridge3 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt4 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge8 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge10 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge9.trans hBridge8
  have hInt11 : (12852947489411111073480069252184553840956925750881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46079111866409301956614556618066356924287482563751697813073425893327784721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8720464818768677392076895320522172514858643041 : Int) * (93383429037322662410929 : Int) * (46079111866409301956614556618066356924287482563751697813073425893327784721 : Int) = (814346907575953617164204406707735814073050762900182530356242468195089 : Int) * 12852947489411111073480069252184553840956925750881 * 3585100764192146255870641 := rfl
  have hBridge15 : (q11EdgeS001G018082E0LogP2 * (q11EdgeS001G018082E0LogY ^ 2)) = N3.frac (814346907575953617164204406707735814073050762900182530356242468195089) (46079111866409301956614556618066356924287482563751697813073425893327784721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46079111866409301956614556618066356924287482563751697813073425893327784721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46079111866409301956614556618066356924287482563751697813073425893327784721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (814346907575953617164204406707735814073050762900182530356242468195089 : Int) * 46079111866409301956614556618066356924287482563751697813073425893327784721 = (814346907575953617164204406707735814073050762900182530356242468195089 : Int) * 46079111866409301956614556618066356924287482563751697813073425893327784721 := rfl
  have hBridge19 : (q11EdgeS001G018082E0LogP2 * (q11EdgeS001G018082E0LogY ^ 2)) = q11EdgeS001G018082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E0LogY ^ 2) 2 q11EdgeS001G018082E0LogP2 q11EdgeS001G018082E0LogP3 q11EdgeS001G018082E0LogP2_exact hBridge19
theorem q11EdgeS001G018082E0LogP4_exact : (q11EdgeS001G018082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082E0LogP4 := by
  have hBridge1 : q11EdgeS001G018082E0LogP4 = N3.frac (76046506655382221432587980119655014662380645948631516684352842502080736027432418019857727681) (165198259165559383200340513487561073009415513907947959912867933949727914266779650758779165672276161) := rfl
  have hBridge2 : q11EdgeS001G018082E0LogP3 = N3.frac (814346907575953617164204406707735814073050762900182530356242468195089) (46079111866409301956614556618066356924287482563751697813073425893327784721) := rfl
  have hBridge3 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt4 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge8 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge10 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge9.trans hBridge8
  have hInt11 : (46079111866409301956614556618066356924287482563751697813073425893327784721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165198259165559383200340513487561073009415513907947959912867933949727914266779650758779165672276161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (814346907575953617164204406707735814073050762900182530356242468195089 : Int) * (93383429037322662410929 : Int) * (165198259165559383200340513487561073009415513907947959912867933949727914266779650758779165672276161 : Int) = (76046506655382221432587980119655014662380645948631516684352842502080736027432418019857727681 : Int) * 46079111866409301956614556618066356924287482563751697813073425893327784721 * 3585100764192146255870641 := rfl
  have hBridge15 : (q11EdgeS001G018082E0LogP3 * (q11EdgeS001G018082E0LogY ^ 2)) = N3.frac (76046506655382221432587980119655014662380645948631516684352842502080736027432418019857727681) (165198259165559383200340513487561073009415513907947959912867933949727914266779650758779165672276161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165198259165559383200340513487561073009415513907947959912867933949727914266779650758779165672276161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165198259165559383200340513487561073009415513907947959912867933949727914266779650758779165672276161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76046506655382221432587980119655014662380645948631516684352842502080736027432418019857727681 : Int) * 165198259165559383200340513487561073009415513907947959912867933949727914266779650758779165672276161 = (76046506655382221432587980119655014662380645948631516684352842502080736027432418019857727681 : Int) * 165198259165559383200340513487561073009415513907947959912867933949727914266779650758779165672276161 := rfl
  have hBridge19 : (q11EdgeS001G018082E0LogP3 * (q11EdgeS001G018082E0LogY ^ 2)) = q11EdgeS001G018082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E0LogY ^ 2) 3 q11EdgeS001G018082E0LogP3 q11EdgeS001G018082E0LogP4 q11EdgeS001G018082E0LogP3_exact hBridge19
theorem q11EdgeS001G018082E0LogP5_exact : (q11EdgeS001G018082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082E0LogP5 := by
  have hBridge1 : q11EdgeS001G018082E0LogP5 = N3.frac (7101483557789171238441653992484413404558931773356961369735438997523901114114300084456322343614633511808123000225649) (592252405177659174173919577984624638683054852370701287658167351110748502614485053632200208367610465392313677242003244089201) := rfl
  have hBridge2 : q11EdgeS001G018082E0LogP4 = N3.frac (76046506655382221432587980119655014662380645948631516684352842502080736027432418019857727681) (165198259165559383200340513487561073009415513907947959912867933949727914266779650758779165672276161) := rfl
  have hBridge3 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt4 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge8 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge10 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge9.trans hBridge8
  have hInt11 : (165198259165559383200340513487561073009415513907947959912867933949727914266779650758779165672276161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (592252405177659174173919577984624638683054852370701287658167351110748502614485053632200208367610465392313677242003244089201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76046506655382221432587980119655014662380645948631516684352842502080736027432418019857727681 : Int) * (93383429037322662410929 : Int) * (592252405177659174173919577984624638683054852370701287658167351110748502614485053632200208367610465392313677242003244089201 : Int) = (7101483557789171238441653992484413404558931773356961369735438997523901114114300084456322343614633511808123000225649 : Int) * 165198259165559383200340513487561073009415513907947959912867933949727914266779650758779165672276161 * 3585100764192146255870641 := rfl
  have hBridge15 : (q11EdgeS001G018082E0LogP4 * (q11EdgeS001G018082E0LogY ^ 2)) = N3.frac (7101483557789171238441653992484413404558931773356961369735438997523901114114300084456322343614633511808123000225649) (592252405177659174173919577984624638683054852370701287658167351110748502614485053632200208367610465392313677242003244089201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (592252405177659174173919577984624638683054852370701287658167351110748502614485053632200208367610465392313677242003244089201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592252405177659174173919577984624638683054852370701287658167351110748502614485053632200208367610465392313677242003244089201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7101483557789171238441653992484413404558931773356961369735438997523901114114300084456322343614633511808123000225649 : Int) * 592252405177659174173919577984624638683054852370701287658167351110748502614485053632200208367610465392313677242003244089201 = (7101483557789171238441653992484413404558931773356961369735438997523901114114300084456322343614633511808123000225649 : Int) * 592252405177659174173919577984624638683054852370701287658167351110748502614485053632200208367610465392313677242003244089201 := rfl
  have hBridge19 : (q11EdgeS001G018082E0LogP4 * (q11EdgeS001G018082E0LogY ^ 2)) = q11EdgeS001G018082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E0LogY ^ 2) 4 q11EdgeS001G018082E0LogP4 q11EdgeS001G018082E0LogP5 q11EdgeS001G018082E0LogP4_exact hBridge19
theorem q11EdgeS001G018082E0LogP6_exact : (q11EdgeS001G018082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082E0LogP6 := by
  have hBridge1 : q11EdgeS001G018082E0LogP6 = N3.frac (663160885878518742757986508560960359295314016817373679306491865652599993323131249838531593516660723910283424969144195336068997717363717921) (2123284550397062543247797194187429099038725492287897099489341225177075021802241259006026140893358771359827759845280165341632013566809804529321047841) := rfl
  have hBridge2 : q11EdgeS001G018082E0LogP5 = N3.frac (7101483557789171238441653992484413404558931773356961369735438997523901114114300084456322343614633511808123000225649) (592252405177659174173919577984624638683054852370701287658167351110748502614485053632200208367610465392313677242003244089201) := rfl
  have hBridge3 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hInt4 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge8 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge10 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge9.trans hBridge8
  have hInt11 : (592252405177659174173919577984624638683054852370701287658167351110748502614485053632200208367610465392313677242003244089201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2123284550397062543247797194187429099038725492287897099489341225177075021802241259006026140893358771359827759845280165341632013566809804529321047841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7101483557789171238441653992484413404558931773356961369735438997523901114114300084456322343614633511808123000225649 : Int) * (93383429037322662410929 : Int) * (2123284550397062543247797194187429099038725492287897099489341225177075021802241259006026140893358771359827759845280165341632013566809804529321047841 : Int) = (663160885878518742757986508560960359295314016817373679306491865652599993323131249838531593516660723910283424969144195336068997717363717921 : Int) * 592252405177659174173919577984624638683054852370701287658167351110748502614485053632200208367610465392313677242003244089201 * 3585100764192146255870641 := rfl
  have hBridge15 : (q11EdgeS001G018082E0LogP5 * (q11EdgeS001G018082E0LogY ^ 2)) = N3.frac (663160885878518742757986508560960359295314016817373679306491865652599993323131249838531593516660723910283424969144195336068997717363717921) (2123284550397062543247797194187429099038725492287897099489341225177075021802241259006026140893358771359827759845280165341632013566809804529321047841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2123284550397062543247797194187429099038725492287897099489341225177075021802241259006026140893358771359827759845280165341632013566809804529321047841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2123284550397062543247797194187429099038725492287897099489341225177075021802241259006026140893358771359827759845280165341632013566809804529321047841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (663160885878518742757986508560960359295314016817373679306491865652599993323131249838531593516660723910283424969144195336068997717363717921 : Int) * 2123284550397062543247797194187429099038725492287897099489341225177075021802241259006026140893358771359827759845280165341632013566809804529321047841 = (663160885878518742757986508560960359295314016817373679306491865652599993323131249838531593516660723910283424969144195336068997717363717921 : Int) * 2123284550397062543247797194187429099038725492287897099489341225177075021802241259006026140893358771359827759845280165341632013566809804529321047841 := rfl
  have hBridge19 : (q11EdgeS001G018082E0LogP5 * (q11EdgeS001G018082E0LogY ^ 2)) = q11EdgeS001G018082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E0LogY ^ 2) 5 q11EdgeS001G018082E0LogP5 q11EdgeS001G018082E0LogP6 q11EdgeS001G018082E0LogP5_exact hBridge19
def q11EdgeS001G018082E0LogPositive : QI := ⟨((964166504985 : Rat) / 549755813888), ((241041626275 : Rat) / 137438953472)⟩
theorem q11EdgeS001G018082E0LogPositive_exact : logPos q11EdgeS001G018082E0LogArgument q11EdgeS001G018082E0LogK = q11EdgeS001G018082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082E0LogArgument q11EdgeS001G018082E0LogK q11EdgeS001G018082E0LogDown q11EdgeS001G018082E0LogUp q11EdgeS001G018082E0LogY q11EdgeS001G018082E0LogH0 q11EdgeS001G018082E0LogP6 q11EdgeS001G018082E0LogPositive
    q11EdgeS001G018082E0LogDown_exact q11EdgeS001G018082E0LogUp_exact q11EdgeS001G018082E0LogY_exact q11EdgeS001G018082E0LogH0_exact q11EdgeS001G018082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E0LogDown = N3.frac (793924604103) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082E0LogUp = N3.frac (99240575513) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G018082E0LogY = N3.frac (-305587023673) (1893436231879) := rfl
  have hBridge7 : q11EdgeS001G018082E0LogH0 = N3.frac (2070256272058064068995732373364349620242266808640562777385295422840990184409078135188286593077599240837500974139913683020532908) (2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465) := rfl
  have hBridge8 : q11EdgeS001G018082E0LogP6 = N3.frac (663160885878518742757986508560960359295314016817373679306491865652599993323131249838531593516660723910283424969144195336068997717363717921) (2123284550397062543247797194187429099038725492287897099489341225177075021802241259006026140893358771359827759845280165341632013566809804529321047841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (793924604103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793924604102 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893436231879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893436231878 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305587023673 : Int) * 1 < (0 : Int) * 1893436231879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305587023672 rfl
  have hBridge16 : q11EdgeS001G018082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G018082E0LogY) = N3.frac (305587023673) (1893436231879) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305587023673) (1893436231879))
  have hInt18 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305587023673 : Int) * (2070256272058064068995732373364349620242266808640562777385295422840990184409078135188286593077599240837500974139913683020532908 : Int) * (3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735 : Int) = (-632643452418584353082749574115263982055222147247225818400882901421808212397777595613889629431112837135816238530654363467372207902071531084 : Int) * 1893436231879 * 2052154583940589038512631337716724373036785063464479961735549871598743561559190710835573721993770262584366891643541240769081465 := rfl
  have hBridge22 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogH0) = N3.frac (-632643452418584353082749574115263982055222147247225818400882901421808212397777595613889629431112837135816238530654363467372207902071531084) (3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-632643452418584353082749574115263982055222147247225818400882901421808212397777595613889629431112837135816238530654363467372207902071531084 : Int) * (3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735 : Int) = (-1265286904837168706165499148230527964110444294494451636801765802843616424795555191227779258862225674271632477061308726934744415804143062168 : Int) * 1 * 3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogH0)) = N3.frac (-1265286904837168706165499148230527964110444294494451636801765802843616424795555191227779258862225674271632477061308726934744415804143062168) (3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2123284550397062543247797194187429099038725492287897099489341225177075021802241259006026140893358771359827759845280165341632013566809804529321047841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4020303898310710775157401593929434594554360297216255158693991824523334173816127460969235009166893182819605378435909020307517812492175762907070191994306928323239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305587023673 : Int) * (663160885878518742757986508560960359295314016817373679306491865652599993323131249838531593516660723910283424969144195336068997717363717921 : Int) * (4020303898310710775157401593929434594554360297216255158693991824523334173816127460969235009166893182819605378435909020307517812492175762907070191994306928323239 : Int) = (202653361331966558445359020501432810479591710055139490655920039971763009753635351182893431495534213957481098114185386514713852996217409431475921343833 : Int) * 1893436231879 * 2123284550397062543247797194187429099038725492287897099489341225177075021802241259006026140893358771359827759845280165341632013566809804529321047841 := rfl
  have hBridge32 : ((-q11EdgeS001G018082E0LogY) * q11EdgeS001G018082E0LogP6) = N3.frac (202653361331966558445359020501432810479591710055139490655920039971763009753635351182893431495534213957481098114185386514713852996217409431475921343833) (4020303898310710775157401593929434594554360297216255158693991824523334173816127460969235009166893182819605378435909020307517812492175762907070191994306928323239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893436231879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305587023673 : Int) * (-305587023673 : Int) * (3585100764192146255870641 : Int) = (93383429037322662410929 : Int) * 1893436231879 * 1893436231879 := rfl
  have hBridge37 : (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) = N3.frac (93383429037322662410929) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G018082E0LogY ^ 2) = (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogY) := pow_two q11EdgeS001G018082E0LogY
  have hBridge39 : (q11EdgeS001G018082E0LogY ^ 2) = N3.frac (93383429037322662410929) (3585100764192146255870641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3585100764192146255870641 - (93383429037322662410929 : Int) * 1) * (3585100764192146255870641 : Int) = (3491717335154823593459712 : Int) * 1 * 3585100764192146255870641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G018082E0LogY ^ 2)) = N3.frac (3491717335154823593459712) (3585100764192146255870641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4020303898310710775157401593929434594554360297216255158693991824523334173816127460969235009166893182819605378435909020307517812492175762907070191994306928323239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3585100764192146255870641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3915584452892007761139861714355325042948101671377015852971048414350983107966763863744487917208338683443358453946068684568339636704899099743251974118450237800448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3491717335154823593459712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (202653361331966558445359020501432810479591710055139490655920039971763009753635351182893431495534213957481098114185386514713852996217409431475921343833 : Int) * 3585100764192146255870641 * (3915584452892007761139861714355325042948101671377015852971048414350983107966763863744487917208338683443358453946068684568339636704899099743251974118450237800448 : Int) = (202653361331966558445359020501432810479591710055139490655920039971763009753635351182893431495534213957481098114185386514713852996217409431475921343833 : Int) * 4020303898310710775157401593929434594554360297216255158693991824523334173816127460969235009166893182819605378435909020307517812492175762907070191994306928323239 * (3491717335154823593459712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G018082E0LogY) * q11EdgeS001G018082E0LogP6) / ((1 : Rat) - (q11EdgeS001G018082E0LogY ^ 2))) = N3.frac (202653361331966558445359020501432810479591710055139490655920039971763009753635351182893431495534213957481098114185386514713852996217409431475921343833) (3915584452892007761139861714355325042948101671377015852971048414350983107966763863744487917208338683443358453946068684568339636704899099743251974118450237800448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3915584452892007761139861714355325042948101671377015852971048414350983107966763863744487917208338683443358453946068684568339636704899099743251974118450237800448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1957792226446003880569930857177662521474050835688507926485524207175491553983381931872243958604169341721679226973034342284169818352449549871625987059225118900224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (202653361331966558445359020501432810479591710055139490655920039971763009753635351182893431495534213957481098114185386514713852996217409431475921343833 : Int) * (1957792226446003880569930857177662521474050835688507926485524207175491553983381931872243958604169341721679226973034342284169818352449549871625987059225118900224 : Int) = (202653361331966558445359020501432810479591710055139490655920039971763009753635351182893431495534213957481098114185386514713852996217409431475921343833 : Int) * 1 * 3915584452892007761139861714355325042948101671377015852971048414350983107966763863744487917208338683443358453946068684568339636704899099743251974118450237800448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G018082E0LogY) * q11EdgeS001G018082E0LogP6) / ((1 : Rat) - (q11EdgeS001G018082E0LogY ^ 2)))) = N3.frac (202653361331966558445359020501432810479591710055139490655920039971763009753635351182893431495534213957481098114185386514713852996217409431475921343833) (1957792226446003880569930857177662521474050835688507926485524207175491553983381931872243958604169341721679226973034342284169818352449549871625987059225118900224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G018082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G018082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G018082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G018082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((99240575513 : Int) * 1099511627776 - (793924604103 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G018082E0LogUp - q11EdgeS001G018082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793924604103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (793924604103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (793924604103 : Int) = (1 : Int) * 1099511627776 * (793924604103 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G018082E0LogUp - q11EdgeS001G018082E0LogDown) / q11EdgeS001G018082E0LogDown) = N3.frac (1) (793924604103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1957792226446003880569930857177662521474050835688507926485524207175491553983381931872243958604169341721679226973034342284169818352449549871625987059225118900224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1265286904837168706165499148230527964110444294494451636801765802843616424795555191227779258862225674271632477061308726934744415804143062168 : Int) * 1957792226446003880569930857177662521474050835688507926485524207175491553983381931872243958604169341721679226973034342284169818352449549871625987059225118900224 - (202653361331966558445359020501432810479591710055139490655920039971763009753635351182893431495534213957481098114185386514713852996217409431475921343833 : Int) * 3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735) * (2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720 : Int) = (-736337370161453563838755019577135901929644908397266483026514661854964567125312203751579415738573063023001075191159806133502637780973776787313927948192413322023051 : Int) * 3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735 * 1957792226446003880569930857177662521474050835688507926485524207175491553983381931872243958604169341721679226973034342284169818352449549871625987059225118900224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082E0LogY) * q11EdgeS001G018082E0LogP6) / ((1 : Rat) - (q11EdgeS001G018082E0LogY ^ 2))))) = N3.frac (-736337370161453563838755019577135901929644908397266483026514661854964567125312203751579415738573063023001075191159806133502637780973776787313927948192413322023051) (2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G018082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (215649606852067421155764593128223439436200019380591073521688505104798578724938023692363908022672232598165465083489862951108564395625994692013551240292073472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-736337370161453563838755019577135901929644908397266483026514661854964567125312203751579415738573063023001075191159806133502637780973776787313927948192413322023051 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720) * (215649606852067421155764593128223439436200019380591073521688505104798578724938023692363908022672232598165465083489862951108564395625994692013551240292073472000000000000000000000 : Int) = (378208147121803578566499838078027345200996192470894686331849915623967794873587477158807634570967214329094916737761446291910520597883780068384997836354445370393535592121614410597 : Int) * 2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082E0LogY) * q11EdgeS001G018082E0LogP6) / ((1 : Rat) - (q11EdgeS001G018082E0LogY ^ 2))))) + ((q11EdgeS001G018082E0LogK : Rat) * L2.lo)) = N3.frac (378208147121803578566499838078027345200996192470894686331849915623967794873587477158807634570967214329094916737761446291910520597883780068384997836354445370393535592121614410597) (215649606852067421155764593128223439436200019380591073521688505104798578724938023692363908022672232598165465083489862951108564395625994692013551240292073472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1957792226446003880569930857177662521474050835688507926485524207175491553983381931872243958604169341721679226973034342284169818352449549871625987059225118900224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1265286904837168706165499148230527964110444294494451636801765802843616424795555191227779258862225674271632477061308726934744415804143062168 : Int) * 1957792226446003880569930857177662521474050835688507926485524207175491553983381931872243958604169341721679226973034342284169818352449549871625987059225118900224 + (202653361331966558445359020501432810479591710055139490655920039971763009753635351182893431495534213957481098114185386514713852996217409431475921343833 : Int) * 3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735) * (2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720 : Int) = (-736337369693324299161912269568356564571335116189409632799142438439789274790539651220681754506089236268317040949378469489734394931984776366051712161483035017768821 : Int) * 3885623842649685916285048290831445688401609058822614811908861653958007290669446133545248203718995473100148027646390620169545901057581022735 * 1957792226446003880569930857177662521474050835688507926485524207175491553983381931872243958604169341721679226973034342284169818352449549871625987059225118900224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082E0LogY) * q11EdgeS001G018082E0LogP6) / ((1 : Rat) - (q11EdgeS001G018082E0LogY ^ 2))))) = N3.frac (-736337369693324299161912269568356564571335116189409632799142438439789274790539651220681754506089236268317040949378469489734394931984776366051712161483035017768821) (2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793924604103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-736337369693324299161912269568356564571335116189409632799142438439789274790539651220681754506089236268317040949378469489734394931984776366051712161483035017768821 : Int) * 793924604103 + (1 : Int) * 2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720) * (2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720 : Int) = (-736337369690476106764474274731856754229293216519208439425886678075867567759271280401139595642727446048169699103031856837105035731375605998868665794674790542110581 : Int) * 2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720 * 793924604103 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082E0LogY) * q11EdgeS001G018082E0LogP6) / ((1 : Rat) - (q11EdgeS001G018082E0LogY ^ 2))))) + ((q11EdgeS001G018082E0LogUp - q11EdgeS001G018082E0LogDown) / q11EdgeS001G018082E0LogDown)) = N3.frac (-736337369690476106764474274731856754229293216519208439425886678075867567759271280401139595642727446048169699103031856837105035731375605998868665794674790542110581) (2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G018082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (215649606852067421155764593128223439436200019380591073521688505104798578724938023692363908022672232598165465083489862951108564395625994692013551240292073472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-736337369690476106764474274731856754229293216519208439425886678075867567759271280401139595642727446048169699103031856837105035731375605998868665794674790542110581 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720) * (215649606852067421155764593128223439436200019380591073521688505104798578724938023692363908022672232598165465083489862951108564395625994692013551240292073472000000000000000000000 : Int) = (378208147166719489008953651145455414425022538896731120146617330663484022531984509393791355191160508412572766832050405419857681373169475600655420826591572719314134007988486724763 : Int) * 2261250021545134482058270140040200212302528715220226655090780459287692744850806131312441772187815589688539507153854665338216140197079230101728015053405012329758720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082E0LogY) * q11EdgeS001G018082E0LogP6) / ((1 : Rat) - (q11EdgeS001G018082E0LogY ^ 2))))) + ((q11EdgeS001G018082E0LogUp - q11EdgeS001G018082E0LogDown) / q11EdgeS001G018082E0LogDown)) + ((q11EdgeS001G018082E0LogK : Rat) * L2.hi)) = N3.frac (378208147166719489008953651145455414425022538896731120146617330663484022531984509393791355191160508412572766832050405419857681373169475600655420826591572719314134007988486724763) (215649606852067421155764593128223439436200019380591073521688505104798578724938023692363908022672232598165465083489862951108564395625994692013551240292073472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (215649606852067421155764593128223439436200019380591073521688505104798578724938023692363908022672232598165465083489862951108564395625994692013551240292073472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1928333009970 : Int) * 215649606852067421155764593128223439436200019380591073521688505104798578724938023692363908022672232598165465083489862951108564395625994692013551240292073472000000000000000000000 ≤ (378208147121803578566499838078027345200996192470894686331849915623967794873587477158807634570967214329094916737761446291910520597883780068384997836354445370393535592121614410597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144835255922947544312790494273602329304092270010076115551131258021691231210533880428555928951058874592330762300570834255723517032239183287073518700915040761428261948526293942272 rfl
  have hInt115 : (378208147121803578566499838078027345200996192470894686331849915623967794873587477158807634570967214329094916737761446291910520597883780068384997836354445370393535592121614410597 : Int) * 1099511627776 < ((1928333009970 : Int)+1) * 215649606852067421155764593128223439436200019380591073521688505104798578724938023692363908022672232598165465083489862951108564395625994692013551240292073472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70814350929119876842974098854621110132107749370514957970557247083107347514404143263807979071613358005834702782919028695385047363386811404940032539377032710571738051473706057727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082E0LogY) * q11EdgeS001G018082E0LogP6) / ((1 : Rat) - (q11EdgeS001G018082E0LogY ^ 2))))) + ((q11EdgeS001G018082E0LogK : Rat) * L2.lo))) = N3.frac (1928333009970) 1099511627776 := root129_rdn_cert (1928333009970 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (215649606852067421155764593128223439436200019380591073521688505104798578724938023692363908022672232598165465083489862951108564395625994692013551240292073472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1928333010200 : Int)-1) * 215649606852067421155764593128223439436200019380591073521688505104798578724938023692363908022672232598165465083489862951108564395625994692013551240292073472000000000000000000000 < (378208147166719489008953651145455414425022538896731120146617330663484022531984509393791355191160508412572766832050405419857681373169475600655420826591572719314134007988486724763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146641090422936481108554706212452065795784837856530056026734425273930490774220446846766025243318594025007790255308415803815516568869917831647532315924896479220026211133017817087 rfl
  have hInt119 : (378208147166719489008953651145455414425022538896731120146617330663484022531984509393791355191160508412572766832050405419857681373169475600655420826591572719314134007988486724763 : Int) * 1099511627776 ≤ (1928333010200 : Int) * 215649606852067421155764593128223439436200019380591073521688505104798578724938023692363908022672232598165465083489862951108564395625994692013551240292073472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69008516429130940047209886915771373640415181524061017494954079830868087950717576845597882779353638573157674828181447147293047826756076860366018924367176992779973788866982182912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082E0LogY) * q11EdgeS001G018082E0LogP6) / ((1 : Rat) - (q11EdgeS001G018082E0LogY ^ 2))))) + ((q11EdgeS001G018082E0LogUp - q11EdgeS001G018082E0LogDown) / q11EdgeS001G018082E0LogDown)) + ((q11EdgeS001G018082E0LogK : Rat) * L2.hi))) = N3.frac (1928333010200) 1099511627776 := root129_rup_cert (1928333010200 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G018082E0LogPositive.lo = N3.frac (964166504985) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G018082E0LogPositive.hi = N3.frac (241041626275) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1928333009970 : Int) * 549755813888 = (964166504985 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082E0LogY) * q11EdgeS001G018082E0LogP6) / ((1 : Rat) - (q11EdgeS001G018082E0LogY ^ 2))))) + ((q11EdgeS001G018082E0LogK : Rat) * L2.lo))) = q11EdgeS001G018082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1928333010200 : Int) * 137438953472 = (241041626275 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G018082E0LogY * q11EdgeS001G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082E0LogY) * q11EdgeS001G018082E0LogP6) / ((1 : Rat) - (q11EdgeS001G018082E0LogY ^ 2))))) + ((q11EdgeS001G018082E0LogUp - q11EdgeS001G018082E0LogDown) / q11EdgeS001G018082E0LogDown)) + ((q11EdgeS001G018082E0LogK : Rat) * L2.hi))) = q11EdgeS001G018082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G018082E0LogValue : QI := ⟨((964166504985 : Rat) / 549755813888), ((241041626275 : Rat) / 137438953472)⟩
theorem q11EdgeS001G018082E0LogValue_exact : logI q11EdgeS001G018082E0LogArgument = q11EdgeS001G018082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082E0LogArgument q11EdgeS001G018082E0LogK q11EdgeS001G018082E0LogPositive q11EdgeS001G018082E0LogValue q11EdgeS001G018082E0LogK_exact q11EdgeS001G018082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E0LogArgument = N3.frac (144996887372281948890298728831190015755454241) (25100897936830131506501887017488256025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt7 : (0 : Int) * 25100897936830131506501887017488256025000000 < (144996887372281948890298728831190015755454241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144996887372281948890298728831190015755454240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082E0LogPositive.lo = N3.frac (964166504985) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G018082E0LogPositive.hi = N3.frac (241041626275) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G018082E0LogValue.lo = N3.frac (964166504985) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G018082E0LogValue.hi = N3.frac (241041626275) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (964166504985 : Int) * 549755813888 = (964166504985 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G018082E0LogPositive.lo = q11EdgeS001G018082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (241041626275 : Int) * 137438953472 = (241041626275 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G018082E0LogPositive.hi = q11EdgeS001G018082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082E0AtanMagnitude : Rat := ((12030486039006049243921 : Rat) / 514094385850000000000)
def q11EdgeS001G018082E0AtanReduced : Rat := ((514094385850000000000 : Rat) / 12030486039006049243921)
def q11EdgeS001G018082E0AtanRatio : Rat := ((514094385850000000000 : Rat) / 12030486039006049243921)
def q11EdgeS001G018082E0AtanDown : Rat := ((11746257657 : Rat) / 274877906944)
def q11EdgeS001G018082E0AtanUp : Rat := ((46985030629 : Rat) / 1099511627776)
def q11EdgeS001G018082E0AtanIndex : Nat := 0
theorem q11EdgeS001G018082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082E0AtanArgument = q11EdgeS001G018082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082E0AtanArgument = N3.frac (12030486039006049243921) (514094385850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (0 : Int) * 514094385850000000000 ≤ (12030486039006049243921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030486039006049243921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082E0AtanMagnitude = N3.frac (12030486039006049243921) (514094385850000000000) := rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12030486039006049243921 : Int) * 514094385850000000000 = (12030486039006049243921 : Int) * 514094385850000000000 := rfl
  have hBridge11 : q11EdgeS001G018082E0AtanArgument = q11EdgeS001G018082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082E0AtanMagnitude = q11EdgeS001G018082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G018082E0AtanMagnitude = N3.frac (12030486039006049243921) (514094385850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (1 : Int) * 514094385850000000000 < (12030486039006049243921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11516391653156049243920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12030486039006049243921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12030486039006049243921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 514094385850000000000 * (12030486039006049243921 : Int) = (514094385850000000000 : Int) * 1 * (12030486039006049243921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082E0AtanMagnitude) = N3.frac (514094385850000000000) (12030486039006049243921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082E0AtanReduced = N3.frac (514094385850000000000) (12030486039006049243921) := rfl
  have hInt14 : (12030486039006049243921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12030486039006049243921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514094385850000000000 : Int) * 12030486039006049243921 = (514094385850000000000 : Int) * 12030486039006049243921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082E0AtanMagnitude) = q11EdgeS001G018082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082E0AtanIndex_exact : atIdx q11EdgeS001G018082E0AtanReduced = q11EdgeS001G018082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G018082E0AtanReduced = N3.frac (514094385850000000000) (12030486039006049243921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12030486039006049243921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12030486039006049243920 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (514094385850000000000 : Int) * 8 < (1 : Int) * 12030486039006049243921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7917730952206049243920 rfl
  have hBridge13 : q11EdgeS001G018082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082E0AtanIndex]
theorem q11EdgeS001G018082E0AtanRatio_exact : (q11EdgeS001G018082E0AtanReduced - (q11EdgeS001G018082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082E0AtanReduced * ((q11EdgeS001G018082E0AtanIndex : Rat) / 4)) = q11EdgeS001G018082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G018082E0AtanReduced = N3.frac (514094385850000000000) (12030486039006049243921) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12030486039006049243921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12030486039006049243921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((514094385850000000000 : Int) * 1 - (0 : Int) * 12030486039006049243921) * (12030486039006049243921 : Int) = (514094385850000000000 : Int) * 12030486039006049243921 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082E0AtanReduced - ((q11EdgeS001G018082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (514094385850000000000) (12030486039006049243921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12030486039006049243921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514094385850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12030486039006049243921 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082E0AtanReduced * ((q11EdgeS001G018082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082E0AtanReduced * ((q11EdgeS001G018082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12030486039006049243921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12030486039006049243921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (514094385850000000000 : Int) * 1 * (12030486039006049243921 : Int) = (514094385850000000000 : Int) * 12030486039006049243921 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082E0AtanReduced - ((q11EdgeS001G018082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082E0AtanReduced * ((q11EdgeS001G018082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (514094385850000000000) (12030486039006049243921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082E0AtanRatio = N3.frac (514094385850000000000) (12030486039006049243921) := rfl
  have hInt35 : (12030486039006049243921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12030486039006049243921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (514094385850000000000 : Int) * 12030486039006049243921 = (514094385850000000000 : Int) * 12030486039006049243921 := rfl
  have hBridge38 : ((q11EdgeS001G018082E0AtanReduced - ((q11EdgeS001G018082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082E0AtanReduced * ((q11EdgeS001G018082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082E0AtanDown_exact : rdn q11EdgeS001G018082E0AtanRatio = q11EdgeS001G018082E0AtanDown := by
  have hBridge1 : q11EdgeS001G018082E0AtanRatio = N3.frac (514094385850000000000) (12030486039006049243921) := rfl
  have hInt2 : 0 < (12030486039006049243921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46985030628 : Int) * 12030486039006049243921 ≤ (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4010894966695572187612 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 < ((46985030628 : Int)+1) * 12030486039006049243921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8019591072310477056308 rfl
  have hBridge5 : (rdn q11EdgeS001G018082E0AtanRatio) = N3.frac (46985030628) 1099511627776 := root129_rdn_cert (46985030628 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46985030628 : Int) * 274877906944 = (11746257657 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082E0AtanRatio) = q11EdgeS001G018082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082E0AtanUp_exact : rup q11EdgeS001G018082E0AtanRatio = q11EdgeS001G018082E0AtanUp := by
  have hBridge1 : q11EdgeS001G018082E0AtanRatio = N3.frac (514094385850000000000) (12030486039006049243921) := rfl
  have hInt2 : 0 < (12030486039006049243921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46985030629 : Int)-1) * 12030486039006049243921 < (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4010894966695572187611 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 ≤ (46985030629 : Int) * 12030486039006049243921 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8019591072310477056309 rfl
  have hBridge5 : (rup q11EdgeS001G018082E0AtanRatio) = N3.frac (46985030629) 1099511627776 := root129_rup_cert (46985030629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082E0AtanUp = N3.frac (46985030629) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46985030629 : Int) * 1099511627776 = (46985030629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082E0AtanRatio) = q11EdgeS001G018082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082E0AtanH0 : Rat := ((947534297440506835370643995508978878994382403643552757133671372196359377187621328482482841878600210092965138815907597 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G018082E0AtanH1 : Rat := ((12534411188484873705114190271422853133429430111207871657410994976326004586084356068947428773161 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G018082E0AtanH2 : Rat := ((33171392478543331870467076325084014267846680064238885348255854502204717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G018082E0AtanH3 : Rat := ((62709839526466970061781583266034535384509519271 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G018082E0AtanH4 : Rat := ((829894729864555877443655 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G018082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082E0AtanP1 : Rat := ((137974568944631129649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G018082E0AtanP2 : Rat := ((19036981675456768957673504365945846863201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G018082E0AtanP3 : Rat := ((2626619340677989404804852408488210828464271880913523798146449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G018082E0AtanP4 : Rat := ((362406671311676810179087344375781301177217007394670202110583489033357171207966401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G018082E0AtanP5 : Rat := ((50002904256887224553560684738383874805938185325538021875922944528829818551229190017566167284666923249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G018082E0AtanP6 : Rat := ((6899129160823675766410698156989067474208918643534226593233114286007222964871108907786930686314454514888154097408051309601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G018082E0AtanH6_exact : hsum (-q11EdgeS001G018082E0AtanDown ^ 2) 6 0 = q11EdgeS001G018082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge8 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (-137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082E0AtanH5_exact : hsum (-q11EdgeS001G018082E0AtanDown ^ 2) 5 1 = q11EdgeS001G018082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge8 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (-137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-137974568944631129649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH6)) = q11EdgeS001G018082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082E0AtanDown ^ 2) 5 0 q11EdgeS001G018082E0AtanH6 q11EdgeS001G018082E0AtanH5 q11EdgeS001G018082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d7f63a7747640790 : q11EdgeS001G018082E0AtanH4 = N3.frac (829894729864555877443655) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanH4_exact : hsum (-q11EdgeS001G018082E0AtanDown ^ 2) 4 2 = q11EdgeS001G018082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge8 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (-137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E0AtanH4 = N3.frac (829894729864555877443655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d7f63a7747640790
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-137974568944631129649 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-137974568944631129649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH5) = N3.frac (-137974568944631129649) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-137974568944631129649 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829894729864555877443655 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH5)) = N3.frac (829894729864555877443655) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829894729864555877443655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829894729864555877443655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH5)) = q11EdgeS001G018082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082E0AtanDown ^ 2) 4 1 q11EdgeS001G018082E0AtanH5 q11EdgeS001G018082E0AtanH4 q11EdgeS001G018082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c74f96811a63525b : q11EdgeS001G018082E0AtanH3 = N3.frac (62709839526466970061781583266034535384509519271) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanH3_exact : hsum (-q11EdgeS001G018082E0AtanDown ^ 2) 3 3 = q11EdgeS001G018082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge8 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (-137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E0AtanH3 = N3.frac (62709839526466970061781583266034535384509519271) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c74f96811a63525b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082E0AtanH4 = N3.frac (829894729864555877443655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d7f63a7747640790
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-137974568944631129649 : Int) * (829894729864555877443655 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-12722707513609243540428484249035802333047455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH4) = N3.frac (-12722707513609243540428484249035802333047455) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-12722707513609243540428484249035802333047455 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62709839526466970061781583266034535384509519271 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH4)) = N3.frac (62709839526466970061781583266034535384509519271) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62709839526466970061781583266034535384509519271 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62709839526466970061781583266034535384509519271 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH4)) = q11EdgeS001G018082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082E0AtanDown ^ 2) 3 2 q11EdgeS001G018082E0AtanH4 q11EdgeS001G018082E0AtanH3 q11EdgeS001G018082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_defddbea4415edeb : q11EdgeS001G018082E0AtanH2 = N3.frac (33171392478543331870467076325084014267846680064238885348255854502204717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanH2_exact : hsum (-q11EdgeS001G018082E0AtanDown ^ 2) 2 4 = q11EdgeS001G018082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge8 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (-137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E0AtanH2 = N3.frac (33171392478543331870467076325084014267846680064238885348255854502204717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_defddbea4415edeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082E0AtanH3 = N3.frac (62709839526466970061781583266034535384509519271) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c74f96811a63525b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-137974568944631129649 : Int) * (62709839526466970061781583266034535384509519271 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-8652363077251271312537252424834144414856372866219989692758664965879 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH3) = N3.frac (-8652363077251271312537252424834144414856372866219989692758664965879) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-8652363077251271312537252424834144414856372866219989692758664965879 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33171392478543331870467076325084014267846680064238885348255854502204717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH3)) = N3.frac (33171392478543331870467076325084014267846680064238885348255854502204717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33171392478543331870467076325084014267846680064238885348255854502204717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33171392478543331870467076325084014267846680064238885348255854502204717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH3)) = q11EdgeS001G018082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082E0AtanDown ^ 2) 2 3 q11EdgeS001G018082E0AtanH3 q11EdgeS001G018082E0AtanH2 q11EdgeS001G018082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_35addf1a595eb3c5 : q11EdgeS001G018082E0AtanH1 = N3.frac (12534411188484873705114190271422853133429430111207871657410994976326004586084356068947428773161) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanH1_exact : hsum (-q11EdgeS001G018082E0AtanDown ^ 2) 1 5 = q11EdgeS001G018082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge8 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (-137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E0AtanH1 = N3.frac (12534411188484873705114190271422853133429430111207871657410994976326004586084356068947428773161) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_35addf1a595eb3c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082E0AtanH2 = N3.frac (33171392478543331870467076325084014267846680064238885348255854502204717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_defddbea4415edeb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-137974568944631129649 : Int) * (33171392478543331870467076325084014267846680064238885348255854502204717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-4576808578520195433145056392972112882538397924765215502543397232328073485932680380766354333 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH2) = N3.frac (-4576808578520195433145056392972112882538397924765215502543397232328073485932680380766354333) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-4576808578520195433145056392972112882538397924765215502543397232328073485932680380766354333 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12534411188484873705114190271422853133429430111207871657410994976326004586084356068947428773161 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH2)) = N3.frac (12534411188484873705114190271422853133429430111207871657410994976326004586084356068947428773161) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12534411188484873705114190271422853133429430111207871657410994976326004586084356068947428773161 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12534411188484873705114190271422853133429430111207871657410994976326004586084356068947428773161 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH2)) = q11EdgeS001G018082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082E0AtanDown ^ 2) 1 4 q11EdgeS001G018082E0AtanH2 q11EdgeS001G018082E0AtanH1 q11EdgeS001G018082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d4b86833be799bea : q11EdgeS001G018082E0AtanH0 = N3.frac (947534297440506835370643995508978878994382403643552757133671372196359377187621328482482841878600210092965138815907597) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanH0_exact : hsum (-q11EdgeS001G018082E0AtanDown ^ 2) 0 6 = q11EdgeS001G018082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge8 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (-137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082E0AtanH0 = N3.frac (947534297440506835370643995508978878994382403643552757133671372196359377187621328482482841878600210092965138815907597) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d4b86833be799bea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082E0AtanH1 = N3.frac (12534411188484873705114190271422853133429430111207871657410994976326004586084356068947428773161) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_35addf1a595eb3c5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-137974568944631129649 : Int) * (12534411188484873705114190271422853133429430111207871657410994976326004586084356068947428773161 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-576476660235320674820406900726828190348822552022053313834437843303302939030301854672939879568072513944347200850163 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH1) = N3.frac (-576476660235320674820406900726828190348822552022053313834437843303302939030301854672939879568072513944347200850163) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-576476660235320674820406900726828190348822552022053313834437843303302939030301854672939879568072513944347200850163 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947534297440506835370643995508978878994382403643552757133671372196359377187621328482482841878600210092965138815907597 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH1)) = N3.frac (947534297440506835370643995508978878994382403643552757133671372196359377187621328482482841878600210092965138815907597) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947534297440506835370643995508978878994382403643552757133671372196359377187621328482482841878600210092965138815907597 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947534297440506835370643995508978878994382403643552757133671372196359377187621328482482841878600210092965138815907597 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082E0AtanDown ^ 2)) * q11EdgeS001G018082E0AtanH1)) = q11EdgeS001G018082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082E0AtanDown ^ 2) 0 5 q11EdgeS001G018082E0AtanH1 q11EdgeS001G018082E0AtanH0 q11EdgeS001G018082E0AtanH1_exact hBridge33
theorem q11EdgeS001G018082E0AtanP0_exact : (q11EdgeS001G018082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G018082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5e62b671776508a7 : q11EdgeS001G018082E0AtanP1 = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanP1_exact : (q11EdgeS001G018082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G018082E0AtanP1 = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5e62b671776508a7
  have hBridge2 : q11EdgeS001G018082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge10 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (137974568944631129649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E0AtanP0 * (q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137974568944631129649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (137974568944631129649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082E0AtanP0 * (q11EdgeS001G018082E0AtanDown ^ 2)) = q11EdgeS001G018082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E0AtanDown ^ 2) 0 q11EdgeS001G018082E0AtanP0 q11EdgeS001G018082E0AtanP1 q11EdgeS001G018082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dc8d70fc3fba726e : q11EdgeS001G018082E0AtanP2 = N3.frac (19036981675456768957673504365945846863201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanP2_exact : (q11EdgeS001G018082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G018082E0AtanP2 = N3.frac (19036981675456768957673504365945846863201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dc8d70fc3fba726e
  have hBridge2 : q11EdgeS001G018082E0AtanP1 = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5e62b671776508a7
  have hBridge3 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge10 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137974568944631129649 : Int) * (137974568944631129649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (19036981675456768957673504365945846863201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E0AtanP1 * (q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (19036981675456768957673504365945846863201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19036981675456768957673504365945846863201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (19036981675456768957673504365945846863201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082E0AtanP1 * (q11EdgeS001G018082E0AtanDown ^ 2)) = q11EdgeS001G018082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E0AtanDown ^ 2) 1 q11EdgeS001G018082E0AtanP1 q11EdgeS001G018082E0AtanP2 q11EdgeS001G018082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f2eb66b36104db46 : q11EdgeS001G018082E0AtanP3 = N3.frac (2626619340677989404804852408488210828464271880913523798146449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanP3_exact : (q11EdgeS001G018082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G018082E0AtanP3 = N3.frac (2626619340677989404804852408488210828464271880913523798146449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f2eb66b36104db46
  have hBridge2 : q11EdgeS001G018082E0AtanP2 = N3.frac (19036981675456768957673504365945846863201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dc8d70fc3fba726e
  have hBridge3 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge10 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19036981675456768957673504365945846863201 : Int) * (137974568944631129649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2626619340677989404804852408488210828464271880913523798146449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E0AtanP2 * (q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (2626619340677989404804852408488210828464271880913523798146449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2626619340677989404804852408488210828464271880913523798146449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2626619340677989404804852408488210828464271880913523798146449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082E0AtanP2 * (q11EdgeS001G018082E0AtanDown ^ 2)) = q11EdgeS001G018082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E0AtanDown ^ 2) 2 q11EdgeS001G018082E0AtanP2 q11EdgeS001G018082E0AtanP3 q11EdgeS001G018082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6b3a4caedf62150f : q11EdgeS001G018082E0AtanP4 = N3.frac (362406671311676810179087344375781301177217007394670202110583489033357171207966401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanP4_exact : (q11EdgeS001G018082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G018082E0AtanP4 = N3.frac (362406671311676810179087344375781301177217007394670202110583489033357171207966401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6b3a4caedf62150f
  have hBridge2 : q11EdgeS001G018082E0AtanP3 = N3.frac (2626619340677989404804852408488210828464271880913523798146449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f2eb66b36104db46
  have hBridge3 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge10 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2626619340677989404804852408488210828464271880913523798146449 : Int) * (137974568944631129649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (362406671311676810179087344375781301177217007394670202110583489033357171207966401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E0AtanP3 * (q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (362406671311676810179087344375781301177217007394670202110583489033357171207966401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (362406671311676810179087344375781301177217007394670202110583489033357171207966401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (362406671311676810179087344375781301177217007394670202110583489033357171207966401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082E0AtanP3 * (q11EdgeS001G018082E0AtanDown ^ 2)) = q11EdgeS001G018082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E0AtanDown ^ 2) 3 q11EdgeS001G018082E0AtanP3 q11EdgeS001G018082E0AtanP4 q11EdgeS001G018082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79156e14fe0e6b92 : q11EdgeS001G018082E0AtanP5 = N3.frac (50002904256887224553560684738383874805938185325538021875922944528829818551229190017566167284666923249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanP5_exact : (q11EdgeS001G018082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G018082E0AtanP5 = N3.frac (50002904256887224553560684738383874805938185325538021875922944528829818551229190017566167284666923249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_79156e14fe0e6b92
  have hBridge2 : q11EdgeS001G018082E0AtanP4 = N3.frac (362406671311676810179087344375781301177217007394670202110583489033357171207966401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6b3a4caedf62150f
  have hBridge3 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge10 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (362406671311676810179087344375781301177217007394670202110583489033357171207966401 : Int) * (137974568944631129649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (50002904256887224553560684738383874805938185325538021875922944528829818551229190017566167284666923249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E0AtanP4 * (q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (50002904256887224553560684738383874805938185325538021875922944528829818551229190017566167284666923249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50002904256887224553560684738383874805938185325538021875922944528829818551229190017566167284666923249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (50002904256887224553560684738383874805938185325538021875922944528829818551229190017566167284666923249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082E0AtanP4 * (q11EdgeS001G018082E0AtanDown ^ 2)) = q11EdgeS001G018082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E0AtanDown ^ 2) 4 q11EdgeS001G018082E0AtanP4 q11EdgeS001G018082E0AtanP5 q11EdgeS001G018082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fd2d2f5dbfd684f7 : q11EdgeS001G018082E0AtanP6 = N3.frac (6899129160823675766410698156989067474208918643534226593233114286007222964871108907786930686314454514888154097408051309601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanP6_exact : (q11EdgeS001G018082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G018082E0AtanP6 = N3.frac (6899129160823675766410698156989067474208918643534226593233114286007222964871108907786930686314454514888154097408051309601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fd2d2f5dbfd684f7
  have hBridge2 : q11EdgeS001G018082E0AtanP5 = N3.frac (50002904256887224553560684738383874805938185325538021875922944528829818551229190017566167284666923249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_79156e14fe0e6b92
  have hBridge3 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11746257657 : Int) * (11746257657 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137974568944631129649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082E0AtanDown ^ 2) = (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanDown) := pow_two q11EdgeS001G018082E0AtanDown
  have hBridge10 : (q11EdgeS001G018082E0AtanDown ^ 2) = N3.frac (137974568944631129649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50002904256887224553560684738383874805938185325538021875922944528829818551229190017566167284666923249 : Int) * (137974568944631129649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (6899129160823675766410698156989067474208918643534226593233114286007222964871108907786930686314454514888154097408051309601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082E0AtanP5 * (q11EdgeS001G018082E0AtanDown ^ 2)) = N3.frac (6899129160823675766410698156989067474208918643534226593233114286007222964871108907786930686314454514888154097408051309601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6899129160823675766410698156989067474208918643534226593233114286007222964871108907786930686314454514888154097408051309601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (6899129160823675766410698156989067474208918643534226593233114286007222964871108907786930686314454514888154097408051309601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082E0AtanP5 * (q11EdgeS001G018082E0AtanDown ^ 2)) = q11EdgeS001G018082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082E0AtanDown ^ 2) 5 q11EdgeS001G018082E0AtanP5 q11EdgeS001G018082E0AtanP6 q11EdgeS001G018082E0AtanP5_exact hBridge19
def q11EdgeS001G018082E0AtanSeries : QI := ⟨((10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927 : Rat) / (5005 * 2 ^ 494)), ((10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G018082E0AtanShifted : QI := ⟨((10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927 : Rat) / (5005 * 2 ^ 494)), ((10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G018082E0AtanPositive : QI := ⟨((7461065676614810481742993262668314249331868813076684742050335988711606419186269167047380700011433271034696484228929150941520783426037595997589656395147010003025306507 : Rat) / (95462799072265625 * 2 ^ 494)), ((7461065676619251190739695575084454908512730416767675217728880335225702220466800375857374254789927933539221294189773246919064343329676914980640988656783452533526060149 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G018082E0AtanValue : QI := ⟨((840076181851 : Rat) / 549755813888), ((210019045463 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_70cd363e284f68e0 : q11EdgeS001G018082E0AtanSeries.lo = N3.frac (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ebefe0844fac7f2f : q11EdgeS001G018082E0AtanSeries.hi = N3.frac (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanSeries_exact : atser q11EdgeS001G018082E0AtanRatio = q11EdgeS001G018082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082E0AtanRatio q11EdgeS001G018082E0AtanDown q11EdgeS001G018082E0AtanUp q11EdgeS001G018082E0AtanH0 q11EdgeS001G018082E0AtanP6 q11EdgeS001G018082E0AtanSeries
    q11EdgeS001G018082E0AtanDown_exact q11EdgeS001G018082E0AtanUp_exact q11EdgeS001G018082E0AtanH0_exact q11EdgeS001G018082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E0AtanDown = N3.frac (11746257657) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G018082E0AtanUp = N3.frac (46985030629) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G018082E0AtanH0 = N3.frac (947534297440506835370643995508978878994382403643552757133671372196359377187621328482482841878600210092965138815907597) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d4b86833be799bea
  have hBridge7 : q11EdgeS001G018082E0AtanP6 = N3.frac (6899129160823675766410698156989067474208918643534226593233114286007222964871108907786930686314454514888154097408051309601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fd2d2f5dbfd684f7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11746257657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11746257657 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (11746257657 : Int) * (947534297440506835370643995508978878994382403643552757133671372196359377187621328482482841878600210092965138815907597 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (11129981996580668916933265465268416769639040768784146272164848728183183241813848155303876271787627982246300443650422524665720229 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanH0) = N3.frac (11129981996580668916933265465268416769639040768784146272164848728183183241813848155303876271787627982246300443650422524665720229) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11746257657 : Int) * (6899129160823675766410698156989067474208918643534226593233114286007222964871108907786930686314454514888154097408051309601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (81038948731957085898087006633248621884216160634303962662337493067968430708423505026173141498649426455283200565275246548849623864857 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanP6) = N3.frac (81038948731957085898087006633248621884216160634303962662337493067968430708423505026173141498649426455283200565275246548849623864857) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (81038948731957085898087006633248621884216160634303962662337493067968430708423505026173141498649426455283200565275246548849623864857 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (81038948731957085898087006633248621884216160634303962662337493067968430708423505026173141498649426455283200565275246548849623864857 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanP6) / (13 : Rat)) = N3.frac (81038948731957085898087006633248621884216160634303962662337493067968430708423505026173141498649426455283200565275246548849623864857) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((11129981996580668916933265465268416769639040768784146272164848728183183241813848155303876271787627982246300443650422524665720229 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (81038948731957085898087006633248621884216160634303962662337493067968430708423505026173141498649426455283200565275246548849623864857 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanH0) - ((q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanP6) / (13 : Rat))) = N3.frac (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((11129981996580668916933265465268416769639040768784146272164848728183183241813848155303876271787627982246300443650422524665720229 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (81038948731957085898087006633248621884216160634303962662337493067968430708423505026173141498649426455283200565275246548849623864857 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10932449618603786046657291375920116359733728224616899780887759298700499133760903520170545280008210543299611562578400991484977625084305828630111839697817 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanH0) + ((q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanP6) / (13 : Rat))) = N3.frac (10932449618603786046657291375920116359733728224616899780887759298700499133760903520170545280008210543299611562578400991484977625084305828630111839697817) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46985030629 : Int) * 274877906944 - (11746257657 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G018082E0AtanUp - q11EdgeS001G018082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((10932449618603786046657291375920116359733728224616899780887759298700499133760903520170545280008210543299611562578400991484977625084305828630111839697817 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanH0) + ((q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G018082E0AtanUp - q11EdgeS001G018082E0AtanDown)) = N3.frac (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082E0AtanSeries.lo = N3.frac (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70cd363e284f68e0
  have hBridge52 : q11EdgeS001G018082E0AtanSeries.hi = N3.frac (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ebefe0844fac7f2f
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanH0) - ((q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanP6) / (13 : Rat))) = q11EdgeS001G018082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanH0) + ((q11EdgeS001G018082E0AtanDown * q11EdgeS001G018082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G018082E0AtanUp - q11EdgeS001G018082E0AtanDown)) = q11EdgeS001G018082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cc891af609c5c18c : q11EdgeS001G018082E0AtanShifted.lo = N3.frac (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74dec98c772e0e45 : q11EdgeS001G018082E0AtanShifted.hi = N3.frac (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanShifted_exact : atanS q11EdgeS001G018082E0AtanReduced = q11EdgeS001G018082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082E0AtanReduced q11EdgeS001G018082E0AtanRatio q11EdgeS001G018082E0AtanIndex q11EdgeS001G018082E0AtanSeries q11EdgeS001G018082E0AtanShifted
    q11EdgeS001G018082E0AtanIndex_exact q11EdgeS001G018082E0AtanRatio_exact q11EdgeS001G018082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E0AtanSeries.lo = N3.frac (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70cd363e284f68e0
  have hBridge5 : q11EdgeS001G018082E0AtanSeries.hi = N3.frac (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ebefe0844fac7f2f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082E0AtanSeries.lo) = N3.frac (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082E0AtanSeries.hi) = N3.frac (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082E0AtanShifted.lo = N3.frac (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cc891af609c5c18c
  have hBridge17 : q11EdgeS001G018082E0AtanShifted.hi = N3.frac (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_74dec98c772e0e45
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082E0AtanSeries.lo) = q11EdgeS001G018082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082E0AtanSeries.hi) = q11EdgeS001G018082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ad8fc16515e0cc3e : q11EdgeS001G018082E0AtanPositive.lo = N3.frac (7461065676614810481742993262668314249331868813076684742050335988711606419186269167047380700011433271034696484228929150941520783426037595997589656395147010003025306507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e34753ae9fcde20 : q11EdgeS001G018082E0AtanPositive.hi = N3.frac (7461065676619251190739695575084454908512730416767675217728880335225702220466800375857374254789927933539221294189773246919064343329676914980640988656783452533526060149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G018082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082E0AtanPositive_exact : atanP q11EdgeS001G018082E0AtanMagnitude = q11EdgeS001G018082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082E0AtanMagnitude q11EdgeS001G018082E0AtanReduced q11EdgeS001G018082E0AtanShifted q11EdgeS001G018082E0AtanPositive
    q11EdgeS001G018082E0AtanReduced_exact q11EdgeS001G018082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E0AtanMagnitude = N3.frac (12030486039006049243921) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (1 : Int) * 514094385850000000000 < (12030486039006049243921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11516391653156049243920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082E0AtanShifted.lo = N3.frac (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cc891af609c5c18c
  have hBridge24 : q11EdgeS001G018082E0AtanShifted.hi = N3.frac (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_74dec98c772e0e45
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (10932449618836607026823660175100875761876413837061058181543121019769866074362445896939028902808056060664244307898824442405896807199975632223789686307737 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7461065676614810481742993262668314249331868813076684742050335988711606419186269167047380700011433271034696484228929150941520783426037595997589656395147010003025306507 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082E0AtanShifted.hi) = N3.frac (7461065676614810481742993262668314249331868813076684742050335988711606419186269167047380700011433271034696484228929150941520783426037595997589656395147010003025306507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (10932449618603785984257300852313160218206733117015460930041315610286447883761033857834853634522111673146292608618342620916913189822365986015901463757927 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7461065676619251190739695575084454908512730416767675217728880335225702220466800375857374254789927933539221294189773246919064343329676914980640988656783452533526060149 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082E0AtanShifted.lo) = N3.frac (7461065676619251190739695575084454908512730416767675217728880335225702220466800375857374254789927933539221294189773246919064343329676914980640988656783452533526060149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082E0AtanPositive.lo = N3.frac (7461065676614810481742993262668314249331868813076684742050335988711606419186269167047380700011433271034696484228929150941520783426037595997589656395147010003025306507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ad8fc16515e0cc3e
  have hBridge46 : q11EdgeS001G018082E0AtanPositive.hi = N3.frac (7461065676619251190739695575084454908512730416767675217728880335225702220466800375857374254789927933539221294189773246919064343329676914980640988656783452533526060149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6e34753ae9fcde20
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7461065676614810481742993262668314249331868813076684742050335988711606419186269167047380700011433271034696484228929150941520783426037595997589656395147010003025306507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7461065676614810481742993262668314249331868813076684742050335988711606419186269167047380700011433271034696484228929150941520783426037595997589656395147010003025306507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082E0AtanShifted.hi) = q11EdgeS001G018082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7461065676619251190739695575084454908512730416767675217728880335225702220466800375857374254789927933539221294189773246919064343329676914980640988656783452533526060149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7461065676619251190739695575084454908512730416767675217728880335225702220466800375857374254789927933539221294189773246919064343329676914980640988656783452533526060149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082E0AtanShifted.lo) = q11EdgeS001G018082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082E0AtanValue_exact : atanI q11EdgeS001G018082E0AtanArgument = q11EdgeS001G018082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082E0AtanArgument q11EdgeS001G018082E0AtanMagnitude q11EdgeS001G018082E0AtanPositive q11EdgeS001G018082E0AtanValue
    q11EdgeS001G018082E0AtanMagnitude_exact q11EdgeS001G018082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E0AtanArgument = N3.frac (12030486039006049243921) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (0 : Int) * 514094385850000000000 ≤ (12030486039006049243921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030486039006049243921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082E0AtanPositive.lo = N3.frac (7461065676614810481742993262668314249331868813076684742050335988711606419186269167047380700011433271034696484228929150941520783426037595997589656395147010003025306507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ad8fc16515e0cc3e
  have hBridge10 : q11EdgeS001G018082E0AtanPositive.hi = N3.frac (7461065676619251190739695575084454908512730416767675217728880335225702220466800375857374254789927933539221294189773246919064343329676914980640988656783452533526060149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6e34753ae9fcde20
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1680152363702 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7461065676614810481742993262668314249331868813076684742050335988711606419186269167047380700011433271034696484228929150941520783426037595997589656395147010003025306507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3388507640630335250438163467871270392644448435589089926953829521083757019415718220218023294587205677377716931318601098945876676951734035908784198445709442032894738432 rfl
  have hInt13 : (7461065676614810481742993262668314249331868813076684742050335988711606419186269167047380700011433271034696484228929150941520783426037595997589656395147010003025306507 : Int) * 1099511627776 < ((1680152363702 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1494102201348271348957115949352103782440468346922841513686820661080300965832071445001392969735537233764449878138473947176534922509152797828085279954290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G018082E0AtanPositive.lo) = N3.frac (1680152363702) 1099511627776 := root129_rdn_cert (1680152363702 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1680152363704 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7461065676619251190739695575084454908512730416767675217728880335225702220466800375857374254789927933539221294189773246919064343329676914980640988656783452533526060149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3388508976095415991816995722374676878018279272105991040228845133683593650812893865569896519542289531660300913089619544419698398941714492529223164278469607343075098623 rfl
  have hInt17 : (7461065676619251190739695575084454908512730416767675217728880335225702220466800375857374254789927933539221294189773246919064343329676914980640988656783452533526060149 : Int) * 1099511627776 ≤ (1680152363704 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1494100865883190607578283694848697297066637510405940400411805048480464334434895799649519744780453379481865896367455501702713200519172341207646314121530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G018082E0AtanPositive.hi) = N3.frac (1680152363704) 1099511627776 := root129_rup_cert (1680152363704 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082E0AtanValue.lo = N3.frac (840076181851) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G018082E0AtanValue.hi = N3.frac (210019045463) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680152363702 : Int) * 549755813888 = (840076181851 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082E0AtanPositive.lo) = q11EdgeS001G018082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680152363704 : Int) * 137438953472 = (210019045463 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082E0AtanPositive.hi) = q11EdgeS001G018082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082E0 : EV := ⟨⟨((-152594523145 : Rat) / 1099511627776), ((-38148630717 : Rat) / 274877906944)⟩, ⟨((964166504985 : Rat) / 1099511627776), ((241041626275 : Rat) / 274877906944)⟩, ⟨((840076181851 : Rat) / 549755813888), ((210019045463 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G018082E0AtU_exact : edge q11EdgeS001G018082E0U q11EdgeS001G018082Y = q11EdgeS001G018082E0 := by
  refine q11Edge082_exact q11EdgeS001G018082E0U q11EdgeS001G018082Y q11EdgeS001G018082E0LogArgument q11EdgeS001G018082E0AtanArgument q11EdgeS001G018082E0LogValue q11EdgeS001G018082E0AtanValue q11EdgeS001G018082E0
    q11EdgeS001G018082E0LogArgument_exact q11EdgeS001G018082E0AtanArgument_exact q11EdgeS001G018082E0LogValue_exact q11EdgeS001G018082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082E0U = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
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
  have hInt18 : (0 : Int) * 5010079633781296645000 ≤ (12030486039006049243921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030486039006049243921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082E0LogValue.lo = N3.frac (964166504985) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G018082E0LogValue.hi = N3.frac (241041626275) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (964166504985 : Int) * (1099511627776 : Int) = (964166504985 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.lo) = N3.frac (964166504985) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (241041626275 : Int) * (274877906944 : Int) = (241041626275 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.hi) = N3.frac (241041626275) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082E0AtanValue.lo = N3.frac (840076181851) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G018082E0AtanValue.hi = N3.frac (210019045463) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((964166504985 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135345122791 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.lo) - (1 : Rat)) = N3.frac (-135345122791) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5508640813426259432127877611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12030486039006049243921 : Int) * (-135345122791 : Int) * (5508640813426259432127877611520000 : Int) = (-1628267610184684950510280455303511 : Int) * 5010079633781296645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1628267610184684950510280455303511) (5508640813426259432127877611520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (840076181851 : Int) * (4303625635489265181349904384 : Int) = (674810076212348064388046875 : Int) * 1002015926756259329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082E0AtanValue.lo) = N3.frac (674810076212348064388046875) (4303625635489265181349904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5508640813426259432127877611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5508640813426259432127877611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1628267610184684950510280455303511 : Int) * 4303625635489265181349904384 + (674810076212348064388046875 : Int) * 5508640813426259432127877611520000) * (5508640813426259432127877611520000 : Int) = (-764510712632879428093580455303511 : Int) * 5508640813426259432127877611520000 * 4303625635489265181349904384 := rfl
  have hBridge57 : ((q11EdgeS001G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082E0AtanValue.lo)) = N3.frac (-764510712632879428093580455303511) (5508640813426259432127877611520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((241041626275 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-33836280669 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.hi) - (1 : Rat)) = N3.frac (-33836280669) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12030486039006049243921 : Int) * (-33836280669 : Int) * (1377160203356564858031969402880000 : Int) = (-407066902200294764006146198063149 : Int) * 5010079633781296645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.hi) - (1 : Rat))) = N3.frac (-407066902200294764006146198063149) (1377160203356564858031969402880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075906408872316295337476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (210019045463 : Int) * (1075906408872316295337476096 : Int) = (168702519053287834216484375 : Int) * 1002015926756259329 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082E0AtanValue.hi) = N3.frac (168702519053287834216484375) (1075906408872316295337476096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075906408872316295337476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-407066902200294764006146198063149 : Int) * 1075906408872316295337476096 + (168702519053287834216484375 : Int) * 1377160203356564858031969402880000) * (1377160203356564858031969402880000 : Int) = (-191127677812086336209046198063149 : Int) * 1377160203356564858031969402880000 * 1075906408872316295337476096 := rfl
  have hBridge77 : ((q11EdgeS001G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082E0AtanValue.hi)) = N3.frac (-191127677812086336209046198063149) (1377160203356564858031969402880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5508640813426259432127877611520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-152594523145 : Int) * 5508640813426259432127877611520000 ≤ (-764510712632879428093580455303511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2697944985495385924033366892478464 rfl
  have hInt80 : (-764510712632879428093580455303511 : Int) * 1099511627776 < ((-152594523145 : Int)+1) * 5508640813426259432127877611520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2810695827930873508094510719041535 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082E0AtanValue.lo))) = N3.frac (-152594523145) 1099511627776 := root129_rdn_cert (-152594523145 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377160203356564858031969402880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-152594522868 : Int)-1) * 1377160203356564858031969402880000 < (-191127677812086336209046198063149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156101018384699132083379032293375 rfl
  have hInt84 : (-191127677812086336209046198063149 : Int) * 1099511627776 ≤ (-152594522868 : Int) * 1377160203356564858031969402880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221059184971865725948590370586624 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082E0AtanValue.hi))) = N3.frac (-152594522868) 1099511627776 := root129_rup_cert (-152594522868 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082E0.g.lo = N3.frac (-152594523145) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-152594523145 : Int) * 1099511627776 = (-152594523145 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082E0AtanValue.lo))) = q11EdgeS001G018082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082E0.g.hi = N3.frac (-38148630717) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-152594522868 : Int) * 274877906944 = (-38148630717 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082E0AtanValue.hi))) = q11EdgeS001G018082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082E0.l.lo = N3.frac (964166504985) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (964166504985 : Int) * 1099511627776 = (964166504985 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.lo) = q11EdgeS001G018082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082E0.l.hi = N3.frac (241041626275) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (241041626275 : Int) * 274877906944 = (241041626275 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082E0LogValue.hi) = q11EdgeS001G018082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082E0.a.lo = N3.frac (840076181851) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (840076181851 : Int) * 549755813888 = (840076181851 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G018082E0AtanValue.lo = q11EdgeS001G018082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082E0.a.hi = N3.frac (210019045463) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (210019045463 : Int) * 137438953472 = (210019045463 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G018082E0AtanValue.hi = q11EdgeS001G018082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082E0_exact : edge (q11EdgeS001G018082X) q11EdgeS001G018082Y = q11EdgeS001G018082E0 := by
  rw [q11EdgeS001G018082E0U_exact]
  exact q11EdgeS001G018082E0AtU_exact

end Li2Lean.P0.Q11Data
end
