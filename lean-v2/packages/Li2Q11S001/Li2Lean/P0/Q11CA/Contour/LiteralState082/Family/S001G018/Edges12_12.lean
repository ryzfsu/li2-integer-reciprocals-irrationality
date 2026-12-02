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
def q11EdgeS001G018082F03U : Rat := ((29565764757240587501421 : Rat) / 5010079633781296645000)
def q11EdgeS001G018082F03LogArgument : Rat := ((874398738718052064670255760785233999677019241 : Rat) / 25100897936830131506501887017488256025000000)
def q11EdgeS001G018082F03AtanArgument : Rat := ((29565764757240587501421 : Rat) / 514094385850000000000)
theorem q11EdgeS001G018082F03U_exact : q11EdgeS001G018082X + frequencyEdge 3 = q11EdgeS001G018082F03U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 2 + (7 : Int) * 5010079633781296645000) * (5010079633781296645000 : Int) = (29565764757240587501421 : Int) * 5010079633781296645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G018082X + frequencyEdge 3) = N3.frac (29565764757240587501421) (5010079633781296645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082F03U = N3.frac (29565764757240587501421) (5010079633781296645000) := rfl
  have hInt9 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29565764757240587501421 : Int) * 5010079633781296645000 = (29565764757240587501421 : Int) * 5010079633781296645000 := rfl
  have hBridge12 : (q11EdgeS001G018082X + frequencyEdge 3) = q11EdgeS001G018082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082F03LogArgument_exact : q11EdgeS001G018082F03U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082F03LogArgument := by
  have hBridge1 : q11EdgeS001G018082F03U = N3.frac (29565764757240587501421) (5010079633781296645000) := rfl
  have hInt2 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29565764757240587501421 : Int) * (29565764757240587501421 : Int) * (25100897936830131506501887017488256025000000 : Int) = (874134445680489575990033260785233999677019241 : Int) * 5010079633781296645000 * 5010079633781296645000 := rfl
  have hBridge6 : (q11EdgeS001G018082F03U * q11EdgeS001G018082F03U) = N3.frac (874134445680489575990033260785233999677019241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03U ^ 2) = (q11EdgeS001G018082F03U * q11EdgeS001G018082F03U) := pow_two q11EdgeS001G018082F03U
  have hBridge8 : (q11EdgeS001G018082F03U ^ 2) = N3.frac (874134445680489575990033260785233999677019241) (25100897936830131506501887017488256025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((874134445680489575990033260785233999677019241 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 25100897936830131506501887017488256025000000) * (25100897936830131506501887017488256025000000 : Int) = (874398738718052064670255760785233999677019241 : Int) * 25100897936830131506501887017488256025000000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082F03U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (874398738718052064670255760785233999677019241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082F03LogArgument = N3.frac (874398738718052064670255760785233999677019241) (25100897936830131506501887017488256025000000) := rfl
  have hInt23 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (874398738718052064670255760785233999677019241 : Int) * 25100897936830131506501887017488256025000000 = (874398738718052064670255760785233999677019241 : Int) * 25100897936830131506501887017488256025000000 := rfl
  have hBridge26 : ((q11EdgeS001G018082F03U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082F03AtanArgument_exact : q11EdgeS001G018082F03U / q11EdgeS001G018082Y = q11EdgeS001G018082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G018082F03U = N3.frac (29565764757240587501421) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29565764757240587501421 : Int) * 1002015926756259329 * (514094385850000000000 : Int) = (29565764757240587501421 : Int) * 5010079633781296645000 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082F03U / q11EdgeS001G018082Y) = N3.frac (29565764757240587501421) (514094385850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082F03AtanArgument = N3.frac (29565764757240587501421) (514094385850000000000) := rfl
  have hInt10 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29565764757240587501421 : Int) * 514094385850000000000 = (29565764757240587501421 : Int) * 514094385850000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082F03U / q11EdgeS001G018082Y) = q11EdgeS001G018082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082F03LogK : Int := 5
def q11EdgeS001G018082F03LogDown : Rat := ((1196933749831 : Rat) / 1099511627776)
def q11EdgeS001G018082F03LogUp : Rat := ((149616718729 : Rat) / 137438953472)
def q11EdgeS001G018082F03LogY : Rat := ((97422122055 : Rat) / 2296445377607)
theorem q11EdgeS001G018082F03LogK_exact : logRed q11EdgeS001G018082F03LogArgument = q11EdgeS001G018082F03LogK := by
  have hBridge1 : q11EdgeS001G018082F03LogArgument = N3.frac (874398738718052064670255760785233999677019241) (25100897936830131506501887017488256025000000) := rfl
  have hInt2 : (25100897936830131506501887017488256025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8991958995513946950333218712151149601494361 : Int) * 874398738718052064670255760785233999677019241 + (-313238101045988364526143346919978977299456150 : Int) * 25100897936830131506501887017488256025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082F03LogArgument.num = (874398738718052064670255760785233999677019241 : Int) ∧ q11EdgeS001G018082F03LogArgument.den = (25100897936830131506501887017488256025000000 : Nat) := N3.canonical hInt2 (8991958995513946950333218712151149601494361) (-313238101045988364526143346919978977299456150) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 874398738718052064670255760785233999677019241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (874398738718052064670255760785233999677019241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 874398738718052064670255760785233999677019241 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25100897936830131506501887017488256025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25100897936830131506501887017488256025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25100897936830131506501887017488256025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (803228733978564208208060384559624192800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (874398738718052064670255760785233999677019241 : Int) * 1 * (803228733978564208208060384559624192800000000 : Int) = (874398738718052064670255760785233999677019241 : Int) * 25100897936830131506501887017488256025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082F03LogArgument / pow2z (5 : Int)) = N3.frac (874398738718052064670255760785233999677019241) (803228733978564208208060384559624192800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (803228733978564208208060384559624192800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803228733978564208208060384559624192799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (874398738718052064670255760785233999677019241 : Int) * 3 ≤ (4 : Int) * 803228733978564208208060384559624192800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 589718719760100638821474255882794772168942277 rfl
  have hBridge42 : (q11EdgeS001G018082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (803228733978564208208060384559624192800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803228733978564208208060384559624192799999999 rfl
  have hInt45 : (2 : Int) * 803228733978564208208060384559624192800000000 ≤ (874398738718052064670255760785233999677019241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016738748197027777594646513236453613431057723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G018082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G018082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 874398738718052064670255760785233999677019241 : Int) - (Nat.log2 25100897936830131506501887017488256025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G018082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G018082F03LogDown_exact : rdn (q11EdgeS001G018082F03LogArgument / pow2z q11EdgeS001G018082F03LogK) = q11EdgeS001G018082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G018082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G018082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F03LogArgument = N3.frac (874398738718052064670255760785233999677019241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (803228733978564208208060384559624192800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (874398738718052064670255760785233999677019241 : Int) * 1 * (803228733978564208208060384559624192800000000 : Int) = (874398738718052064670255760785233999677019241 : Int) * 25100897936830131506501887017488256025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F03LogArgument / pow2z q11EdgeS001G018082F03LogK) = N3.frac (874398738718052064670255760785233999677019241) (803228733978564208208060384559624192800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (803228733978564208208060384559624192800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196933749831 : Int) * 803228733978564208208060384559624192800000000 ≤ (874398738718052064670255760785233999677019241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197119837633387100983024241687972514782038016 rfl
  have hInt18 : (874398738718052064670255760785233999677019241 : Int) * 1099511627776 < ((1196933749831 : Int)+1) * 803228733978564208208060384559624192800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606108896345177107225036142871651678017961983 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082F03LogArgument / pow2z q11EdgeS001G018082F03LogK)) = N3.frac (1196933749831) 1099511627776 := root129_rdn_cert (1196933749831 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082F03LogDown = N3.frac (1196933749831) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196933749831 : Int) * 1099511627776 = (1196933749831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082F03LogArgument / pow2z q11EdgeS001G018082F03LogK)) = q11EdgeS001G018082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082F03LogUp_exact : rup (q11EdgeS001G018082F03LogArgument / pow2z q11EdgeS001G018082F03LogK) = q11EdgeS001G018082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G018082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G018082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F03LogArgument = N3.frac (874398738718052064670255760785233999677019241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (803228733978564208208060384559624192800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (874398738718052064670255760785233999677019241 : Int) * 1 * (803228733978564208208060384559624192800000000 : Int) = (874398738718052064670255760785233999677019241 : Int) * 25100897936830131506501887017488256025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F03LogArgument / pow2z q11EdgeS001G018082F03LogK) = N3.frac (874398738718052064670255760785233999677019241) (803228733978564208208060384559624192800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (803228733978564208208060384559624192800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196933749832 : Int)-1) * 803228733978564208208060384559624192800000000 < (874398738718052064670255760785233999677019241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197119837633387100983024241687972514782038015 rfl
  have hInt18 : (874398738718052064670255760785233999677019241 : Int) * 1099511627776 ≤ (1196933749832 : Int) * 803228733978564208208060384559624192800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 606108896345177107225036142871651678017961984 rfl
  have hBridge19 : (rup (q11EdgeS001G018082F03LogArgument / pow2z q11EdgeS001G018082F03LogK)) = N3.frac (1196933749832) 1099511627776 := root129_rup_cert (1196933749832 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082F03LogUp = N3.frac (149616718729) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196933749832 : Int) * 137438953472 = (149616718729 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082F03LogArgument / pow2z q11EdgeS001G018082F03LogK)) = q11EdgeS001G018082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082F03LogY_exact : logCoordinate q11EdgeS001G018082F03LogDown = q11EdgeS001G018082F03LogY := by
  have hBridge1 : q11EdgeS001G018082F03LogDown = N3.frac (1196933749831) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1196933749831 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (97422122055 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082F03LogDown - (1 : Rat)) = N3.frac (97422122055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1196933749831 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2296445377607 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082F03LogDown + (1 : Rat)) = N3.frac (2296445377607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97422122055 : Int) * 1099511627776 * (2296445377607 : Int) = (97422122055 : Int) * 1099511627776 * (2296445377607 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082F03LogDown - (1 : Rat)) / (q11EdgeS001G018082F03LogDown + (1 : Rat))) = N3.frac (97422122055) (2296445377607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082F03LogDown = ((q11EdgeS001G018082F03LogDown - (1 : Rat)) / (q11EdgeS001G018082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082F03LogDown = N3.frac (97422122055) (2296445377607) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt23 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97422122055 : Int) * 2296445377607 = (97422122055 : Int) * 2296445377607 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082F03LogDown = q11EdgeS001G018082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082F03LogH0 : Rat := ((314277046163489935437394707799793936421598626897560361042395672403853032678708732030546119467168074618889215262829575403965148 : Rat) / 314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173)
def q11EdgeS001G018082F03LogH1 : Rat := ((59622337335447615299013748716581057794578942331709639672368628218187970347230197643391838052272359597 : Rat) / 178673826815030394594686996942625639803536948456478713804793406779079936521361992682400315332950395431)
def q11EdgeS001G018082F03LogH2 : Rat := ((11308009297515299667757924880042709549217056975131793489804446138843565681248 : Rat) / 56467355473502970866868633460384752846567073300108939256581623139972565886865)
def q11EdgeS001G018082F03LogH3 : Rat := ((306355406090655640087055970838481875672375142525911 : Rat) / 2141485828792502997744697640859909344118462410239277)
def q11EdgeS001G018082F03LogH4 : Rat := ((58095694724449418844318164 : Rat) / 522092475860923124887598451)
def q11EdgeS001G018082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082F03LogP1 : Rat := ((9491069865699317423025 : Rat) / 5273661372332556817046449)
def q11EdgeS001G018082F03LogP2 : Rat := ((90080407195585659264973114141396326800150625 : Rat) / 27811504270032506464216852478700121352187823509601)
def q11EdgeS001G018082F03LogP3 : Rat := ((854959438223947009901004004055438740141871939131497704256843140625 : Rat) / 146668455775332391861996450546453903497576813766516725341770449714214456849)
def q11EdgeS001G018082F03LogP4 : Rat := ((8114479760522520618157948041943036696390342655171838640561804783167493883448522687890625 : Rat) / 773479769762036340236740246504872899582411032279128631189581847528484573685549751871862836939179201)
def q11EdgeS001G018082F03LogP5 : Rat := ((77015094330922309168157200717288957882812984487888227863190218434202661003977906681328181939854543248056640625 : Rat) / 4079070384074730649848629387763642409098508245741677867516866881303670274508548434925146701189250663037303386590151151707249)
def q11EdgeS001G018082F03LogP6 : Rat := ((730955641008207063503637901129575637652532714094604953210657319777148546968458810642835554759011051983457026376641648886113525390625 : Rat) / 21511635919520633652847503104709019323845978932719615228303357235764487067627724511733555156884663669744600519143627594954991759250000774112083008801)
theorem q11EdgeS001G018082F03LogH6_exact : hsum (q11EdgeS001G018082F03LogY ^ 2) 6 0 = q11EdgeS001G018082F03LogH6 := by
  have hBridge1 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt2 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge6 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge8 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082F03LogH5_exact : hsum (q11EdgeS001G018082F03LogY ^ 2) 5 1 = q11EdgeS001G018082F03LogH5 := by
  have hBridge1 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt2 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge6 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge8 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9491069865699317423025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5273661372332556817046449 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH6)) = q11EdgeS001G018082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F03LogY ^ 2) 5 0 q11EdgeS001G018082F03LogH6 q11EdgeS001G018082F03LogH5 q11EdgeS001G018082F03LogH6_exact hBridge32
theorem q11EdgeS001G018082F03LogH4_exact : hsum (q11EdgeS001G018082F03LogY ^ 2) 4 2 = q11EdgeS001G018082F03LogH4 := by
  have hBridge1 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt2 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge6 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge8 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F03LogH4 = N3.frac (58095694724449418844318164) (522092475860923124887598451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58010275095658124987510939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9491069865699317423025 : Int) * (1 : Int) * (58010275095658124987510939 : Int) = (9491069865699317423025 : Int) * 5273661372332556817046449 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH5) = N3.frac (9491069865699317423025) (58010275095658124987510939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58010275095658124987510939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522092475860923124887598451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58010275095658124987510939 + (9491069865699317423025 : Int) * 9) * (522092475860923124887598451 : Int) = (58095694724449418844318164 : Int) * 9 * 58010275095658124987510939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH5)) = N3.frac (58095694724449418844318164) (522092475860923124887598451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522092475860923124887598451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522092475860923124887598451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58095694724449418844318164 : Int) * 522092475860923124887598451 = (58095694724449418844318164 : Int) * 522092475860923124887598451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH5)) = q11EdgeS001G018082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F03LogY ^ 2) 4 1 q11EdgeS001G018082F03LogH5 q11EdgeS001G018082F03LogH4 q11EdgeS001G018082F03LogH5_exact hBridge32
theorem q11EdgeS001G018082F03LogH3_exact : hsum (q11EdgeS001G018082F03LogY ^ 2) 3 3 = q11EdgeS001G018082F03LogH3 := by
  have hBridge1 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt2 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge6 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge8 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F03LogH3 = N3.frac (306355406090655640087055970838481875672375142525911) (2141485828792502997744697640859909344118462410239277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F03LogH4 = N3.frac (58095694724449418844318164) (522092475860923124887598451) := rfl
  have hInt19 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522092475860923124887598451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305926546970357571106385377265701334874066058605611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9491069865699317423025 : Int) * (58095694724449418844318164 : Int) * (305926546970357571106385377265701334874066058605611 : Int) = (61265588614009854381513367540077256901297702900 : Int) * 5273661372332556817046449 * 522092475860923124887598451 := rfl
  have hBridge23 : ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH4) = N3.frac (61265588614009854381513367540077256901297702900) (305926546970357571106385377265701334874066058605611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305926546970357571106385377265701334874066058605611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2141485828792502997744697640859909344118462410239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305926546970357571106385377265701334874066058605611 + (61265588614009854381513367540077256901297702900 : Int) * 7) * (2141485828792502997744697640859909344118462410239277 : Int) = (306355406090655640087055970838481875672375142525911 : Int) * 7 * 305926546970357571106385377265701334874066058605611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH4)) = N3.frac (306355406090655640087055970838481875672375142525911) (2141485828792502997744697640859909344118462410239277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2141485828792502997744697640859909344118462410239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2141485828792502997744697640859909344118462410239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306355406090655640087055970838481875672375142525911 : Int) * 2141485828792502997744697640859909344118462410239277 = (306355406090655640087055970838481875672375142525911 : Int) * 2141485828792502997744697640859909344118462410239277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH4)) = q11EdgeS001G018082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F03LogY ^ 2) 3 2 q11EdgeS001G018082F03LogH4 q11EdgeS001G018082F03LogH3 q11EdgeS001G018082F03LogH4_exact hBridge32
theorem q11EdgeS001G018082F03LogH2_exact : hsum (q11EdgeS001G018082F03LogY ^ 2) 2 4 = q11EdgeS001G018082F03LogH2 := by
  have hBridge1 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt2 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge6 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge8 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F03LogH2 = N3.frac (11308009297515299667757924880042709549217056975131793489804446138843565681248) (56467355473502970866868633460384752846567073300108939256581623139972565886865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F03LogH3 = N3.frac (306355406090655640087055970838481875672375142525911) (2141485828792502997744697640859909344118462410239277) := rfl
  have hInt19 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2141485828792502997744697640859909344118462410239277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11293471094700594173373726692076950569313414660021787851316324627994513177373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9491069865699317423025 : Int) * (306355406090655640087055970838481875672375142525911 : Int) * (11293471094700594173373726692076950569313414660021787851316324627994513177373 : Int) = (2907640562941098876839637593151795980728463022001127697624302169810500775 : Int) * 5273661372332556817046449 * 2141485828792502997744697640859909344118462410239277 := rfl
  have hBridge23 : ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH3) = N3.frac (2907640562941098876839637593151795980728463022001127697624302169810500775) (11293471094700594173373726692076950569313414660021787851316324627994513177373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11293471094700594173373726692076950569313414660021787851316324627994513177373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56467355473502970866868633460384752846567073300108939256581623139972565886865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11293471094700594173373726692076950569313414660021787851316324627994513177373 + (2907640562941098876839637593151795980728463022001127697624302169810500775 : Int) * 5) * (56467355473502970866868633460384752846567073300108939256581623139972565886865 : Int) = (11308009297515299667757924880042709549217056975131793489804446138843565681248 : Int) * 5 * 11293471094700594173373726692076950569313414660021787851316324627994513177373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH3)) = N3.frac (11308009297515299667757924880042709549217056975131793489804446138843565681248) (56467355473502970866868633460384752846567073300108939256581623139972565886865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56467355473502970866868633460384752846567073300108939256581623139972565886865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56467355473502970866868633460384752846567073300108939256581623139972565886865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11308009297515299667757924880042709549217056975131793489804446138843565681248 : Int) * 56467355473502970866868633460384752846567073300108939256581623139972565886865 = (11308009297515299667757924880042709549217056975131793489804446138843565681248 : Int) * 56467355473502970866868633460384752846567073300108939256581623139972565886865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH3)) = q11EdgeS001G018082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F03LogY ^ 2) 2 3 q11EdgeS001G018082F03LogH3 q11EdgeS001G018082F03LogH2 q11EdgeS001G018082F03LogH3_exact hBridge32
theorem q11EdgeS001G018082F03LogH1_exact : hsum (q11EdgeS001G018082F03LogY ^ 2) 1 5 = q11EdgeS001G018082F03LogH1 := by
  have hBridge1 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt2 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge6 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge8 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F03LogH1 = N3.frac (59622337335447615299013748716581057794578942331709639672368628218187970347230197643391838052272359597) (178673826815030394594686996942625639803536948456478713804793406779079936521361992682400315332950395431) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F03LogH2 = N3.frac (11308009297515299667757924880042709549217056975131793489804446138843565681248) (56467355473502970866868633460384752846567073300108939256581623139972565886865) := rfl
  have hInt19 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56467355473502970866868633460384752846567073300108939256581623139972565886865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59557942271676798198228998980875213267845649485492904601597802259693312173787330894133438444316798477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9491069865699317423025 : Int) * (11308009297515299667757924880042709549217056975131793489804446138843565681248 : Int) * (59557942271676798198228998980875213267845649485492904601597802259693312173787330894133438444316798477 : Int) = (21465021256939033594916578568614842244430948738911690256941986164886057814288916419466535985187040 : Int) * 5273661372332556817046449 * 56467355473502970866868633460384752846567073300108939256581623139972565886865 := rfl
  have hBridge23 : ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH2) = N3.frac (21465021256939033594916578568614842244430948738911690256941986164886057814288916419466535985187040) (59557942271676798198228998980875213267845649485492904601597802259693312173787330894133438444316798477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59557942271676798198228998980875213267845649485492904601597802259693312173787330894133438444316798477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (178673826815030394594686996942625639803536948456478713804793406779079936521361992682400315332950395431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59557942271676798198228998980875213267845649485492904601597802259693312173787330894133438444316798477 + (21465021256939033594916578568614842244430948738911690256941986164886057814288916419466535985187040 : Int) * 3) * (178673826815030394594686996942625639803536948456478713804793406779079936521361992682400315332950395431 : Int) = (59622337335447615299013748716581057794578942331709639672368628218187970347230197643391838052272359597 : Int) * 3 * 59557942271676798198228998980875213267845649485492904601597802259693312173787330894133438444316798477 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH2)) = N3.frac (59622337335447615299013748716581057794578942331709639672368628218187970347230197643391838052272359597) (178673826815030394594686996942625639803536948456478713804793406779079936521361992682400315332950395431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (178673826815030394594686996942625639803536948456478713804793406779079936521361992682400315332950395431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178673826815030394594686996942625639803536948456478713804793406779079936521361992682400315332950395431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59622337335447615299013748716581057794578942331709639672368628218187970347230197643391838052272359597 : Int) * 178673826815030394594686996942625639803536948456478713804793406779079936521361992682400315332950395431 = (59622337335447615299013748716581057794578942331709639672368628218187970347230197643391838052272359597 : Int) * 178673826815030394594686996942625639803536948456478713804793406779079936521361992682400315332950395431 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH2)) = q11EdgeS001G018082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F03LogY ^ 2) 1 4 q11EdgeS001G018082F03LogH2 q11EdgeS001G018082F03LogH1 q11EdgeS001G018082F03LogH2_exact hBridge32
theorem q11EdgeS001G018082F03LogH0_exact : hsum (q11EdgeS001G018082F03LogY ^ 2) 0 6 = q11EdgeS001G018082F03LogH0 := by
  have hBridge1 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt2 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge6 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge8 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F03LogH0 = N3.frac (314277046163489935437394707799793936421598626897560361042395672403853032678708732030546119467168074618889215262829575403965148) (314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F03LogH1 = N3.frac (59622337335447615299013748716581057794578942331709639672368628218187970347230197643391838052272359597) (178673826815030394594686996942625639803536948456478713804793406779079936521361992682400315332950395431) := rfl
  have hInt19 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178673826815030394594686996942625639803536948456478713804793406779079936521361992682400315332950395431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9491069865699317423025 : Int) * (59622337335447615299013748716581057794578942331709639672368628218187970347230197643391838052272359597 : Int) * (314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 : Int) = (188626589735675399050244941993470921013491975451165243596922543470421541550502541309823475595773565016854495387936722506975 : Int) * 5273661372332556817046449 * 178673826815030394594686996942625639803536948456478713804793406779079936521361992682400315332950395431 := rfl
  have hBridge23 : ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH1) = N3.frac (188626589735675399050244941993470921013491975451165243596922543470421541550502541309823475595773565016854495387936722506975) (314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 + (188626589735675399050244941993470921013491975451165243596922543470421541550502541309823475595773565016854495387936722506975 : Int) * 1) * (314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 : Int) = (314277046163489935437394707799793936421598626897560361042395672403853032678708732030546119467168074618889215262829575403965148 : Int) * 1 * 314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH1)) = N3.frac (314277046163489935437394707799793936421598626897560361042395672403853032678708732030546119467168074618889215262829575403965148) (314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (314277046163489935437394707799793936421598626897560361042395672403853032678708732030546119467168074618889215262829575403965148 : Int) * 314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 = (314277046163489935437394707799793936421598626897560361042395672403853032678708732030546119467168074618889215262829575403965148 : Int) * 314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082F03LogY ^ 2) * q11EdgeS001G018082F03LogH1)) = q11EdgeS001G018082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F03LogY ^ 2) 0 5 q11EdgeS001G018082F03LogH1 q11EdgeS001G018082F03LogH0 q11EdgeS001G018082F03LogH1_exact hBridge32
theorem q11EdgeS001G018082F03LogP0_exact : (q11EdgeS001G018082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082F03LogP0 := by
  have hBridge1 : q11EdgeS001G018082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082F03LogP1_exact : (q11EdgeS001G018082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082F03LogP1 := by
  have hBridge1 : q11EdgeS001G018082F03LogP1 = N3.frac (9491069865699317423025) (5273661372332556817046449) := rfl
  have hBridge2 : q11EdgeS001G018082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt4 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge8 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge10 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9491069865699317423025 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 1 * 5273661372332556817046449 := rfl
  have hBridge15 : (q11EdgeS001G018082F03LogP0 * (q11EdgeS001G018082F03LogY ^ 2)) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9491069865699317423025 : Int) * 5273661372332556817046449 = (9491069865699317423025 : Int) * 5273661372332556817046449 := rfl
  have hBridge19 : (q11EdgeS001G018082F03LogP0 * (q11EdgeS001G018082F03LogY ^ 2)) = q11EdgeS001G018082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F03LogY ^ 2) 0 q11EdgeS001G018082F03LogP0 q11EdgeS001G018082F03LogP1 q11EdgeS001G018082F03LogP0_exact hBridge19
theorem q11EdgeS001G018082F03LogP2_exact : (q11EdgeS001G018082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082F03LogP2 := by
  have hBridge1 : q11EdgeS001G018082F03LogP2 = N3.frac (90080407195585659264973114141396326800150625) (27811504270032506464216852478700121352187823509601) := rfl
  have hBridge2 : q11EdgeS001G018082F03LogP1 = N3.frac (9491069865699317423025) (5273661372332556817046449) := rfl
  have hBridge3 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt4 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge8 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge10 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge9.trans hBridge8
  have hInt11 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27811504270032506464216852478700121352187823509601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9491069865699317423025 : Int) * (9491069865699317423025 : Int) * (27811504270032506464216852478700121352187823509601 : Int) = (90080407195585659264973114141396326800150625 : Int) * 5273661372332556817046449 * 5273661372332556817046449 := rfl
  have hBridge15 : (q11EdgeS001G018082F03LogP1 * (q11EdgeS001G018082F03LogY ^ 2)) = N3.frac (90080407195585659264973114141396326800150625) (27811504270032506464216852478700121352187823509601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27811504270032506464216852478700121352187823509601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27811504270032506464216852478700121352187823509601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90080407195585659264973114141396326800150625 : Int) * 27811504270032506464216852478700121352187823509601 = (90080407195585659264973114141396326800150625 : Int) * 27811504270032506464216852478700121352187823509601 := rfl
  have hBridge19 : (q11EdgeS001G018082F03LogP1 * (q11EdgeS001G018082F03LogY ^ 2)) = q11EdgeS001G018082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F03LogY ^ 2) 1 q11EdgeS001G018082F03LogP1 q11EdgeS001G018082F03LogP2 q11EdgeS001G018082F03LogP1_exact hBridge19
theorem q11EdgeS001G018082F03LogP3_exact : (q11EdgeS001G018082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082F03LogP3 := by
  have hBridge1 : q11EdgeS001G018082F03LogP3 = N3.frac (854959438223947009901004004055438740141871939131497704256843140625) (146668455775332391861996450546453903497576813766516725341770449714214456849) := rfl
  have hBridge2 : q11EdgeS001G018082F03LogP2 = N3.frac (90080407195585659264973114141396326800150625) (27811504270032506464216852478700121352187823509601) := rfl
  have hBridge3 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt4 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge8 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge10 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge9.trans hBridge8
  have hInt11 : (27811504270032506464216852478700121352187823509601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146668455775332391861996450546453903497576813766516725341770449714214456849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90080407195585659264973114141396326800150625 : Int) * (9491069865699317423025 : Int) * (146668455775332391861996450546453903497576813766516725341770449714214456849 : Int) = (854959438223947009901004004055438740141871939131497704256843140625 : Int) * 27811504270032506464216852478700121352187823509601 * 5273661372332556817046449 := rfl
  have hBridge15 : (q11EdgeS001G018082F03LogP2 * (q11EdgeS001G018082F03LogY ^ 2)) = N3.frac (854959438223947009901004004055438740141871939131497704256843140625) (146668455775332391861996450546453903497576813766516725341770449714214456849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146668455775332391861996450546453903497576813766516725341770449714214456849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146668455775332391861996450546453903497576813766516725341770449714214456849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (854959438223947009901004004055438740141871939131497704256843140625 : Int) * 146668455775332391861996450546453903497576813766516725341770449714214456849 = (854959438223947009901004004055438740141871939131497704256843140625 : Int) * 146668455775332391861996450546453903497576813766516725341770449714214456849 := rfl
  have hBridge19 : (q11EdgeS001G018082F03LogP2 * (q11EdgeS001G018082F03LogY ^ 2)) = q11EdgeS001G018082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F03LogY ^ 2) 2 q11EdgeS001G018082F03LogP2 q11EdgeS001G018082F03LogP3 q11EdgeS001G018082F03LogP2_exact hBridge19
theorem q11EdgeS001G018082F03LogP4_exact : (q11EdgeS001G018082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082F03LogP4 := by
  have hBridge1 : q11EdgeS001G018082F03LogP4 = N3.frac (8114479760522520618157948041943036696390342655171838640561804783167493883448522687890625) (773479769762036340236740246504872899582411032279128631189581847528484573685549751871862836939179201) := rfl
  have hBridge2 : q11EdgeS001G018082F03LogP3 = N3.frac (854959438223947009901004004055438740141871939131497704256843140625) (146668455775332391861996450546453903497576813766516725341770449714214456849) := rfl
  have hBridge3 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt4 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge8 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge10 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge9.trans hBridge8
  have hInt11 : (146668455775332391861996450546453903497576813766516725341770449714214456849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (773479769762036340236740246504872899582411032279128631189581847528484573685549751871862836939179201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (854959438223947009901004004055438740141871939131497704256843140625 : Int) * (9491069865699317423025 : Int) * (773479769762036340236740246504872899582411032279128631189581847528484573685549751871862836939179201 : Int) = (8114479760522520618157948041943036696390342655171838640561804783167493883448522687890625 : Int) * 146668455775332391861996450546453903497576813766516725341770449714214456849 * 5273661372332556817046449 := rfl
  have hBridge15 : (q11EdgeS001G018082F03LogP3 * (q11EdgeS001G018082F03LogY ^ 2)) = N3.frac (8114479760522520618157948041943036696390342655171838640561804783167493883448522687890625) (773479769762036340236740246504872899582411032279128631189581847528484573685549751871862836939179201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (773479769762036340236740246504872899582411032279128631189581847528484573685549751871862836939179201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (773479769762036340236740246504872899582411032279128631189581847528484573685549751871862836939179201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8114479760522520618157948041943036696390342655171838640561804783167493883448522687890625 : Int) * 773479769762036340236740246504872899582411032279128631189581847528484573685549751871862836939179201 = (8114479760522520618157948041943036696390342655171838640561804783167493883448522687890625 : Int) * 773479769762036340236740246504872899582411032279128631189581847528484573685549751871862836939179201 := rfl
  have hBridge19 : (q11EdgeS001G018082F03LogP3 * (q11EdgeS001G018082F03LogY ^ 2)) = q11EdgeS001G018082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F03LogY ^ 2) 3 q11EdgeS001G018082F03LogP3 q11EdgeS001G018082F03LogP4 q11EdgeS001G018082F03LogP3_exact hBridge19
theorem q11EdgeS001G018082F03LogP5_exact : (q11EdgeS001G018082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082F03LogP5 := by
  have hBridge1 : q11EdgeS001G018082F03LogP5 = N3.frac (77015094330922309168157200717288957882812984487888227863190218434202661003977906681328181939854543248056640625) (4079070384074730649848629387763642409098508245741677867516866881303670274508548434925146701189250663037303386590151151707249) := rfl
  have hBridge2 : q11EdgeS001G018082F03LogP4 = N3.frac (8114479760522520618157948041943036696390342655171838640561804783167493883448522687890625) (773479769762036340236740246504872899582411032279128631189581847528484573685549751871862836939179201) := rfl
  have hBridge3 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt4 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge8 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge10 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge9.trans hBridge8
  have hInt11 : (773479769762036340236740246504872899582411032279128631189581847528484573685549751871862836939179201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4079070384074730649848629387763642409098508245741677867516866881303670274508548434925146701189250663037303386590151151707249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8114479760522520618157948041943036696390342655171838640561804783167493883448522687890625 : Int) * (9491069865699317423025 : Int) * (4079070384074730649848629387763642409098508245741677867516866881303670274508548434925146701189250663037303386590151151707249 : Int) = (77015094330922309168157200717288957882812984487888227863190218434202661003977906681328181939854543248056640625 : Int) * 773479769762036340236740246504872899582411032279128631189581847528484573685549751871862836939179201 * 5273661372332556817046449 := rfl
  have hBridge15 : (q11EdgeS001G018082F03LogP4 * (q11EdgeS001G018082F03LogY ^ 2)) = N3.frac (77015094330922309168157200717288957882812984487888227863190218434202661003977906681328181939854543248056640625) (4079070384074730649848629387763642409098508245741677867516866881303670274508548434925146701189250663037303386590151151707249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4079070384074730649848629387763642409098508245741677867516866881303670274508548434925146701189250663037303386590151151707249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4079070384074730649848629387763642409098508245741677867516866881303670274508548434925146701189250663037303386590151151707249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77015094330922309168157200717288957882812984487888227863190218434202661003977906681328181939854543248056640625 : Int) * 4079070384074730649848629387763642409098508245741677867516866881303670274508548434925146701189250663037303386590151151707249 = (77015094330922309168157200717288957882812984487888227863190218434202661003977906681328181939854543248056640625 : Int) * 4079070384074730649848629387763642409098508245741677867516866881303670274508548434925146701189250663037303386590151151707249 := rfl
  have hBridge19 : (q11EdgeS001G018082F03LogP4 * (q11EdgeS001G018082F03LogY ^ 2)) = q11EdgeS001G018082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F03LogY ^ 2) 4 q11EdgeS001G018082F03LogP4 q11EdgeS001G018082F03LogP5 q11EdgeS001G018082F03LogP4_exact hBridge19
theorem q11EdgeS001G018082F03LogP6_exact : (q11EdgeS001G018082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082F03LogP6 := by
  have hBridge1 : q11EdgeS001G018082F03LogP6 = N3.frac (730955641008207063503637901129575637652532714094604953210657319777148546968458810642835554759011051983457026376641648886113525390625) (21511635919520633652847503104709019323845978932719615228303357235764487067627724511733555156884663669744600519143627594954991759250000774112083008801) := rfl
  have hBridge2 : q11EdgeS001G018082F03LogP5 = N3.frac (77015094330922309168157200717288957882812984487888227863190218434202661003977906681328181939854543248056640625) (4079070384074730649848629387763642409098508245741677867516866881303670274508548434925146701189250663037303386590151151707249) := rfl
  have hBridge3 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hInt4 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge8 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge10 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge9.trans hBridge8
  have hInt11 : (4079070384074730649848629387763642409098508245741677867516866881303670274508548434925146701189250663037303386590151151707249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21511635919520633652847503104709019323845978932719615228303357235764487067627724511733555156884663669744600519143627594954991759250000774112083008801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77015094330922309168157200717288957882812984487888227863190218434202661003977906681328181939854543248056640625 : Int) * (9491069865699317423025 : Int) * (21511635919520633652847503104709019323845978932719615228303357235764487067627724511733555156884663669744600519143627594954991759250000774112083008801 : Int) = (730955641008207063503637901129575637652532714094604953210657319777148546968458810642835554759011051983457026376641648886113525390625 : Int) * 4079070384074730649848629387763642409098508245741677867516866881303670274508548434925146701189250663037303386590151151707249 * 5273661372332556817046449 := rfl
  have hBridge15 : (q11EdgeS001G018082F03LogP5 * (q11EdgeS001G018082F03LogY ^ 2)) = N3.frac (730955641008207063503637901129575637652532714094604953210657319777148546968458810642835554759011051983457026376641648886113525390625) (21511635919520633652847503104709019323845978932719615228303357235764487067627724511733555156884663669744600519143627594954991759250000774112083008801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21511635919520633652847503104709019323845978932719615228303357235764487067627724511733555156884663669744600519143627594954991759250000774112083008801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21511635919520633652847503104709019323845978932719615228303357235764487067627724511733555156884663669744600519143627594954991759250000774112083008801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (730955641008207063503637901129575637652532714094604953210657319777148546968458810642835554759011051983457026376641648886113525390625 : Int) * 21511635919520633652847503104709019323845978932719615228303357235764487067627724511733555156884663669744600519143627594954991759250000774112083008801 = (730955641008207063503637901129575637652532714094604953210657319777148546968458810642835554759011051983457026376641648886113525390625 : Int) * 21511635919520633652847503104709019323845978932719615228303357235764487067627724511733555156884663669744600519143627594954991759250000774112083008801 := rfl
  have hBridge19 : (q11EdgeS001G018082F03LogP5 * (q11EdgeS001G018082F03LogY ^ 2)) = q11EdgeS001G018082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F03LogY ^ 2) 5 q11EdgeS001G018082F03LogP5 q11EdgeS001G018082F03LogP6 q11EdgeS001G018082F03LogP5_exact hBridge19
def q11EdgeS001G018082F03LogPositive : QI := ⟨((3903962131513 : Rat) / 1099511627776), ((3903962131515 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082F03LogPositive_exact : logPos q11EdgeS001G018082F03LogArgument q11EdgeS001G018082F03LogK = q11EdgeS001G018082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082F03LogArgument q11EdgeS001G018082F03LogK q11EdgeS001G018082F03LogDown q11EdgeS001G018082F03LogUp q11EdgeS001G018082F03LogY q11EdgeS001G018082F03LogH0 q11EdgeS001G018082F03LogP6 q11EdgeS001G018082F03LogPositive
    q11EdgeS001G018082F03LogDown_exact q11EdgeS001G018082F03LogUp_exact q11EdgeS001G018082F03LogY_exact q11EdgeS001G018082F03LogH0_exact q11EdgeS001G018082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F03LogDown = N3.frac (1196933749831) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082F03LogUp = N3.frac (149616718729) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G018082F03LogY = N3.frac (97422122055) (2296445377607) := rfl
  have hBridge7 : q11EdgeS001G018082F03LogH0 = N3.frac (314277046163489935437394707799793936421598626897560361042395672403853032678708732030546119467168074618889215262829575403965148) (314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173) := rfl
  have hBridge8 : q11EdgeS001G018082F03LogP6 = N3.frac (730955641008207063503637901129575637652532714094604953210657319777148546968458810642835554759011051983457026376641648886113525390625) (21511635919520633652847503104709019323845978932719615228303357235764487067627724511733555156884663669744600519143627594954991759250000774112083008801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1196933749831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196933749830 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2296445377607 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296445377606 rfl
  have hInt15 : (0 : Int) * 2296445377607 ≤ (97422122055 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97422122055 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G018082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97422122055 : Int) * (314277046163489935437394707799793936421598626897560361042395672403853032678708732030546119467168074618889215262829575403965148 : Int) * (721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011 : Int) = (30617536750424385974945937034482585377913891367834531475202138226531965401907065691674152039037059730720772737858551799668918579422139140 : Int) * 2296445377607 * 314088419573754260038344462857800465500585134922109195798798749860382611137158229489236295991572301053872360767441638681458173 := rfl
  have hBridge21 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogH0) = N3.frac (30617536750424385974945937034482585377913891367834531475202138226531965401907065691674152039037059730720772737858551799668918579422139140) (721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (30617536750424385974945937034482585377913891367834531475202138226531965401907065691674152039037059730720772737858551799668918579422139140 : Int) * (721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011 : Int) = (61235073500848771949891874068965170755827782735669062950404276453063930803814131383348304078074119461441545475717103599337837158844278280 : Int) * 1 * 721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogH0)) = N3.frac (61235073500848771949891874068965170755827782735669062950404276453063930803814131383348304078074119461441545475717103599337837158844278280) (721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21511635919520633652847503104709019323845978932719615228303357235764487067627724511733555156884663669744600519143627594954991759250000774112083008801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49400296872147866211341296018080608741008138909657863640416850721230993229339017962050133774424563586813833480434156104564201298740441262820864775287341149319207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97422122055 : Int) * (730955641008207063503637901129575637652532714094604953210657319777148546968458810642835554759011051983457026376641648886113525390625 : Int) * (49400296872147866211341296018080608741008138909657863640416850721230993229339017962050133774424563586813833480434156104564201298740441262820864775287341149319207 : Int) = (71211249675092311797364547540369540141739495752405022568696221534108531142627094485686458427026010817426300264512537118779406665191810302734375 : Int) * 2296445377607 * 21511635919520633652847503104709019323845978932719615228303357235764487067627724511733555156884663669744600519143627594954991759250000774112083008801 := rfl
  have hBridge31 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogP6) = N3.frac (71211249675092311797364547540369540141739495752405022568696221534108531142627094485686458427026010817426300264512537118779406665191810302734375) (49400296872147866211341296018080608741008138909657863640416850721230993229339017962050133774424563586813833480434156104564201298740441262820864775287341149319207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2296445377607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (97422122055 : Int) * (97422122055 : Int) * (5273661372332556817046449 : Int) = (9491069865699317423025 : Int) * 2296445377607 * 2296445377607 := rfl
  have hBridge36 : (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) = N3.frac (9491069865699317423025) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G018082F03LogY ^ 2) = (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogY) := pow_two q11EdgeS001G018082F03LogY
  have hBridge38 : (q11EdgeS001G018082F03LogY ^ 2) = N3.frac (9491069865699317423025) (5273661372332556817046449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5273661372332556817046449 - (9491069865699317423025 : Int) * 1) * (5273661372332556817046449 : Int) = (5264170302466857499623424 : Int) * 1 * 5273661372332556817046449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G018082F03LogY ^ 2)) = N3.frac (5264170302466857499623424) (5273661372332556817046449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49400296872147866211341296018080608741008138909657863640416850721230993229339017962050133774424563586813833480434156104564201298740441262820864775287341149319207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5273661372332556817046449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49311390581831303112491510834195870290900117113034822225068264848466108802696925148778734022855957535182863770903643522516753709986278383246932798840459474501632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5264170302466857499623424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (71211249675092311797364547540369540141739495752405022568696221534108531142627094485686458427026010817426300264512537118779406665191810302734375 : Int) * 5273661372332556817046449 * (49311390581831303112491510834195870290900117113034822225068264848466108802696925148778734022855957535182863770903643522516753709986278383246932798840459474501632 : Int) = (71211249675092311797364547540369540141739495752405022568696221534108531142627094485686458427026010817426300264512537118779406665191810302734375 : Int) * 49400296872147866211341296018080608741008138909657863640416850721230993229339017962050133774424563586813833480434156104564201298740441262820864775287341149319207 * (5264170302466857499623424 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogP6) / ((1 : Rat) - (q11EdgeS001G018082F03LogY ^ 2))) = N3.frac (71211249675092311797364547540369540141739495752405022568696221534108531142627094485686458427026010817426300264512537118779406665191810302734375) (49311390581831303112491510834195870290900117113034822225068264848466108802696925148778734022855957535182863770903643522516753709986278383246932798840459474501632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49311390581831303112491510834195870290900117113034822225068264848466108802696925148778734022855957535182863770903643522516753709986278383246932798840459474501632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24655695290915651556245755417097935145450058556517411112534132424233054401348462574389367011427978767591431885451821761258376854993139191623466399420229737250816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (71211249675092311797364547540369540141739495752405022568696221534108531142627094485686458427026010817426300264512537118779406665191810302734375 : Int) * (24655695290915651556245755417097935145450058556517411112534132424233054401348462574389367011427978767591431885451821761258376854993139191623466399420229737250816 : Int) = (71211249675092311797364547540369540141739495752405022568696221534108531142627094485686458427026010817426300264512537118779406665191810302734375 : Int) * 1 * 49311390581831303112491510834195870290900117113034822225068264848466108802696925148778734022855957535182863770903643522516753709986278383246932798840459474501632 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogP6) / ((1 : Rat) - (q11EdgeS001G018082F03LogY ^ 2)))) = N3.frac (71211249675092311797364547540369540141739495752405022568696221534108531142627094485686458427026010817426300264512537118779406665191810302734375) (24655695290915651556245755417097935145450058556517411112534132424233054401348462574389367011427978767591431885451821761258376854993139191623466399420229737250816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G018082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G018082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G018082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G018082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((149616718729 : Int) * 1099511627776 - (1196933749831 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G018082F03LogUp - q11EdgeS001G018082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196933749831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1196933749831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1196933749831 : Int) = (1 : Int) * 1099511627776 * (1196933749831 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G018082F03LogUp - q11EdgeS001G018082F03LogDown) / q11EdgeS001G018082F03LogDown) = N3.frac (1) (1196933749831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24655695290915651556245755417097935145450058556517411112534132424233054401348462574389367011427978767591431885451821761258376854993139191623466399420229737250816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((61235073500848771949891874068965170755827782735669062950404276453063930803814131383348304078074119461441545475717103599337837158844278280 : Int) * 24655695290915651556245755417097935145450058556517411112534132424233054401348462574389367011427978767591431885451821761258376854993139191623466399420229737250816 - (71211249675092311797364547540369540141739495752405022568696221534108531142627094485686458427026010817426300264512537118779406665191810302734375 : Int) * 721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011) * (1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832 : Int) = (161175927696271659714560916066347676711698305461726228195887680786272308655089037884543588360607569379659968655105939872029547383066805189265955700818685220668485 : Int) * 721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011 * 24655695290915651556245755417097935145450058556517411112534132424233054401348462574389367011427978767591431885451821761258376854993139191623466399420229737250816 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogP6) / ((1 : Rat) - (q11EdgeS001G018082F03LogY ^ 2))))) = N3.frac (161175927696271659714560916066347676711698305461726228195887680786272308655089037884543588360607569379659968655105939872029547383066805189265955700818685220668485) (1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G018082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (181053975811052815421192471229223347301450205693420472685349292437166708841689264128492475498195110807851815717677142678918363364646121764660540843520897843200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((161175927696271659714560916066347676711698305461726228195887680786272308655089037884543588360607569379659968655105939872029547383066805189265955700818685220668485 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832) * (181053975811052815421192471229223347301450205693420472685349292437166708841689264128492475498195110807851815717677142678918363364646121764660540843520897843200000000000000000000 : Int) = (642856198579687486880298279509474311604412963052996489124467492752614084946327157752031820095202352708622461342656512855462672371910634185610372011236566525519979229184142950197 : Int) * 1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogP6) / ((1 : Rat) - (q11EdgeS001G018082F03LogY ^ 2))))) + ((q11EdgeS001G018082F03LogK : Rat) * L2.lo)) = N3.frac (642856198579687486880298279509474311604412963052996489124467492752614084946327157752031820095202352708622461342656512855462672371910634185610372011236566525519979229184142950197) (181053975811052815421192471229223347301450205693420472685349292437166708841689264128492475498195110807851815717677142678918363364646121764660540843520897843200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24655695290915651556245755417097935145450058556517411112534132424233054401348462574389367011427978767591431885451821761258376854993139191623466399420229737250816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((61235073500848771949891874068965170755827782735669062950404276453063930803814131383348304078074119461441545475717103599337837158844278280 : Int) * 24655695290915651556245755417097935145450058556517411112534132424233054401348462574389367011427978767591431885451821761258376854993139191623466399420229737250816 + (71211249675092311797364547540369540141739495752405022568696221534108531142627094485686458427026010817426300264512537118779406665191810302734375 : Int) * 721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011) * (1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832 : Int) = (161175927696271670681093366030563693505838626678635410023770026656645784234307154137257384325180120175374566417111605755679788117997521481294582140357471841762235 : Int) * 721286899290035951680380820306619176341951606445654094679059493120125883962367973988316808490416273383301797572168046253176071684361332011 * 24655695290915651556245755417097935145450058556517411112534132424233054401348462574389367011427978767591431885451821761258376854993139191623466399420229737250816 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogP6) / ((1 : Rat) - (q11EdgeS001G018082F03LogY ^ 2))))) = N3.frac (161175927696271670681093366030563693505838626678635410023770026656645784234307154137257384325180120175374566417111605755679788117997521481294582140357471841762235) (1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196933749831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((161175927696271670681093366030563693505838626678635410023770026656645784234307154137257384325180120175374566417111605755679788117997521481294582140357471841762235 : Int) * 1196933749831 + (1 : Int) * 1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832) * (1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832 : Int) = (161175927697857797346557148446503007102276428690649561223769385191289008881469664304820372532794891057193924125198633720131870784736008042069792920842204212837307 : Int) * 1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832 * 1196933749831 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogP6) / ((1 : Rat) - (q11EdgeS001G018082F03LogY ^ 2))))) + ((q11EdgeS001G018082F03LogUp - q11EdgeS001G018082F03LogDown) / q11EdgeS001G018082F03LogDown)) = N3.frac (161175927697857797346557148446503007102276428690649561223769385191289008881469664304820372532794891057193924125198633720131870784736008042069792920842204212837307) (1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G018082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (181053975811052815421192471229223347301450205693420472685349292437166708841689264128492475498195110807851815717677142678918363364646121764660540843520897843200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((161175927697857797346557148446503007102276428690649561223769385191289008881469664304820372532794891057193924125198633720131870784736008042069792920842204212837307 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832) * (181053975811052815421192471229223347301450205693420472685349292437166708841689264128492475498195110807851815717677142678918363364646121764660540843520897843200000000000000000000 : Int) = (642856198579838752753395572892801591290361596157750559221330283523075730406904766566615265655343580408729450418268816176693086254887943816089070008253080119283698460196181033163 : Int) * 1898488537400505169830923167116541006199654508851840655665128196665945188903831618227981259879954365104540255179790275616895017834471717755006912755357689768312832 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogP6) / ((1 : Rat) - (q11EdgeS001G018082F03LogY ^ 2))))) + ((q11EdgeS001G018082F03LogUp - q11EdgeS001G018082F03LogDown) / q11EdgeS001G018082F03LogDown)) + ((q11EdgeS001G018082F03LogK : Rat) * L2.hi)) = N3.frac (642856198579838752753395572892801591290361596157750559221330283523075730406904766566615265655343580408729450418268816176693086254887943816089070008253080119283698460196181033163) (181053975811052815421192471229223347301450205693420472685349292437166708841689264128492475498195110807851815717677142678918363364646121764660540843520897843200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (181053975811052815421192471229223347301450205693420472685349292437166708841689264128492475498195110807851815717677142678918363364646121764660540843520897843200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903962131513 : Int) * 181053975811052815421192471229223347301450205693420472685349292437166708841689264128492475498195110807851815717677142678918363364646121764660540843520897843200000000000000000000 ≤ (642856198579687486880298279509474311604412963052996489124467492752614084946327157752031820095202352708622461342656512855462672371910634185610372011236566525519979229184142950197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22795712797088515607621019710921616397439567208115355696480146356627949894108522908214740985967235669763187808075902885120261311826257828388883389188554328366779618578369871872 rfl
  have hInt114 : (642856198579687486880298279509474311604412963052996489124467492752614084946327157752031820095202352708622461342656512855462672371910634185610372011236566525519979229184142950197 : Int) * 1099511627776 < ((3903962131513 : Int)+1) * 181053975811052815421192471229223347301450205693420472685349292437166708841689264128492475498195110807851815717677142678918363364646121764660540843520897843200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158258263013964299813571451518301730904010638485305116988869146080538758947580741220277734512227875138088627909601239793798102052819863936271657454332343514833220381421630128127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogP6) / ((1 : Rat) - (q11EdgeS001G018082F03LogY ^ 2))))) + ((q11EdgeS001G018082F03LogK : Rat) * L2.lo))) = N3.frac (3903962131513) 1099511627776 := root129_rdn_cert (3903962131513 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (181053975811052815421192471229223347301450205693420472685349292437166708841689264128492475498195110807851815717677142678918363364646121764660540843520897843200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903962131515 : Int)-1) * 181053975811052815421192471229223347301450205693420472685349292437166708841689264128492475498195110807851815717677142678918363364646121764660540843520897843200000000000000000000 < (642856198579838752753395572892801591290361596157750559221330283523075730406904766566615265655343580408729450418268816176693086254887943816089070008253080119283698460196181033163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8060323342198594908440174925097928826337697877507953967523833254549145952829253993283638479468452742644540709102147836772387027974432856465995577246190507047752071827567935487 rfl
  have hInt118 : (642856198579838752753395572892801591290361596157750559221330283523075730406904766566615265655343580408729450418268816176693086254887943816089070008253080119283698460196181033163 : Int) * 1099511627776 ≤ (3903962131515 : Int) * 181053975811052815421192471229223347301450205693420472685349292437166708841689264128492475498195110807851815717677142678918363364646121764660540843520897843200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172993652468854220512752296304125418475112507815912518717825459182617562888860010135208837018726658065207275008574994842145976336671688908194545266274707336152247928172432064512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogP6) / ((1 : Rat) - (q11EdgeS001G018082F03LogY ^ 2))))) + ((q11EdgeS001G018082F03LogUp - q11EdgeS001G018082F03LogDown) / q11EdgeS001G018082F03LogDown)) + ((q11EdgeS001G018082F03LogK : Rat) * L2.hi))) = N3.frac (3903962131515) 1099511627776 := root129_rup_cert (3903962131515 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G018082F03LogPositive.lo = N3.frac (3903962131513) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G018082F03LogPositive.hi = N3.frac (3903962131515) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903962131513 : Int) * 1099511627776 = (3903962131513 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogP6) / ((1 : Rat) - (q11EdgeS001G018082F03LogY ^ 2))))) + ((q11EdgeS001G018082F03LogK : Rat) * L2.lo))) = q11EdgeS001G018082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903962131515 : Int) * 1099511627776 = (3903962131515 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G018082F03LogY * q11EdgeS001G018082F03LogP6) / ((1 : Rat) - (q11EdgeS001G018082F03LogY ^ 2))))) + ((q11EdgeS001G018082F03LogUp - q11EdgeS001G018082F03LogDown) / q11EdgeS001G018082F03LogDown)) + ((q11EdgeS001G018082F03LogK : Rat) * L2.hi))) = q11EdgeS001G018082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G018082F03LogValue : QI := ⟨((3903962131513 : Rat) / 1099511627776), ((3903962131515 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G018082F03LogValue_exact : logI q11EdgeS001G018082F03LogArgument = q11EdgeS001G018082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082F03LogArgument q11EdgeS001G018082F03LogK q11EdgeS001G018082F03LogPositive q11EdgeS001G018082F03LogValue q11EdgeS001G018082F03LogK_exact q11EdgeS001G018082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F03LogArgument = N3.frac (874398738718052064670255760785233999677019241) (25100897936830131506501887017488256025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt7 : (0 : Int) * 25100897936830131506501887017488256025000000 < (874398738718052064670255760785233999677019241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 874398738718052064670255760785233999677019240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082F03LogPositive.lo = N3.frac (3903962131513) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G018082F03LogPositive.hi = N3.frac (3903962131515) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G018082F03LogValue.lo = N3.frac (3903962131513) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G018082F03LogValue.hi = N3.frac (3903962131515) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3903962131513 : Int) * 1099511627776 = (3903962131513 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G018082F03LogPositive.lo = q11EdgeS001G018082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3903962131515 : Int) * 1099511627776 = (3903962131515 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G018082F03LogPositive.hi = q11EdgeS001G018082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082F03AtanMagnitude : Rat := ((29565764757240587501421 : Rat) / 514094385850000000000)
def q11EdgeS001G018082F03AtanReduced : Rat := ((514094385850000000000 : Rat) / 29565764757240587501421)
def q11EdgeS001G018082F03AtanRatio : Rat := ((514094385850000000000 : Rat) / 29565764757240587501421)
def q11EdgeS001G018082F03AtanDown : Rat := ((19118489227 : Rat) / 1099511627776)
def q11EdgeS001G018082F03AtanUp : Rat := ((4779622307 : Rat) / 274877906944)
def q11EdgeS001G018082F03AtanIndex : Nat := 0
theorem q11EdgeS001G018082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082F03AtanArgument = q11EdgeS001G018082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082F03AtanArgument = N3.frac (29565764757240587501421) (514094385850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (0 : Int) * 514094385850000000000 ≤ (29565764757240587501421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29565764757240587501421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082F03AtanMagnitude = N3.frac (29565764757240587501421) (514094385850000000000) := rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29565764757240587501421 : Int) * 514094385850000000000 = (29565764757240587501421 : Int) * 514094385850000000000 := rfl
  have hBridge11 : q11EdgeS001G018082F03AtanArgument = q11EdgeS001G018082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082F03AtanMagnitude = q11EdgeS001G018082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G018082F03AtanMagnitude = N3.frac (29565764757240587501421) (514094385850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (1 : Int) * 514094385850000000000 < (29565764757240587501421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29051670371390587501420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29565764757240587501421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29565764757240587501421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 514094385850000000000 * (29565764757240587501421 : Int) = (514094385850000000000 : Int) * 1 * (29565764757240587501421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082F03AtanMagnitude) = N3.frac (514094385850000000000) (29565764757240587501421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082F03AtanReduced = N3.frac (514094385850000000000) (29565764757240587501421) := rfl
  have hInt14 : (29565764757240587501421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29565764757240587501421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514094385850000000000 : Int) * 29565764757240587501421 = (514094385850000000000 : Int) * 29565764757240587501421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082F03AtanMagnitude) = q11EdgeS001G018082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082F03AtanIndex_exact : atIdx q11EdgeS001G018082F03AtanReduced = q11EdgeS001G018082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G018082F03AtanReduced = N3.frac (514094385850000000000) (29565764757240587501421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29565764757240587501421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29565764757240587501420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (514094385850000000000 : Int) * 8 < (1 : Int) * 29565764757240587501421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25453009670440587501420 rfl
  have hBridge13 : q11EdgeS001G018082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082F03AtanIndex]
theorem q11EdgeS001G018082F03AtanRatio_exact : (q11EdgeS001G018082F03AtanReduced - (q11EdgeS001G018082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082F03AtanReduced * ((q11EdgeS001G018082F03AtanIndex : Rat) / 4)) = q11EdgeS001G018082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G018082F03AtanReduced = N3.frac (514094385850000000000) (29565764757240587501421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29565764757240587501421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29565764757240587501421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((514094385850000000000 : Int) * 1 - (0 : Int) * 29565764757240587501421) * (29565764757240587501421 : Int) = (514094385850000000000 : Int) * 29565764757240587501421 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082F03AtanReduced - ((q11EdgeS001G018082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (514094385850000000000) (29565764757240587501421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29565764757240587501421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514094385850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29565764757240587501421 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082F03AtanReduced * ((q11EdgeS001G018082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082F03AtanReduced * ((q11EdgeS001G018082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29565764757240587501421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29565764757240587501421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (514094385850000000000 : Int) * 1 * (29565764757240587501421 : Int) = (514094385850000000000 : Int) * 29565764757240587501421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082F03AtanReduced - ((q11EdgeS001G018082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082F03AtanReduced * ((q11EdgeS001G018082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (514094385850000000000) (29565764757240587501421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082F03AtanRatio = N3.frac (514094385850000000000) (29565764757240587501421) := rfl
  have hInt35 : (29565764757240587501421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29565764757240587501421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (514094385850000000000 : Int) * 29565764757240587501421 = (514094385850000000000 : Int) * 29565764757240587501421 := rfl
  have hBridge38 : ((q11EdgeS001G018082F03AtanReduced - ((q11EdgeS001G018082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082F03AtanReduced * ((q11EdgeS001G018082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082F03AtanDown_exact : rdn q11EdgeS001G018082F03AtanRatio = q11EdgeS001G018082F03AtanDown := by
  have hBridge1 : q11EdgeS001G018082F03AtanRatio = N3.frac (514094385850000000000) (29565764757240587501421) := rfl
  have hInt2 : 0 < (29565764757240587501421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19118489227 : Int) * 29565764757240587501421 ≤ (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17116078976531764308433 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 < ((19118489227 : Int)+1) * 29565764757240587501421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12449685780708823192987 rfl
  have hBridge5 : (rdn q11EdgeS001G018082F03AtanRatio) = N3.frac (19118489227) 1099511627776 := root129_rdn_cert (19118489227 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19118489227 : Int) * 1099511627776 = (19118489227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082F03AtanRatio) = q11EdgeS001G018082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082F03AtanUp_exact : rup q11EdgeS001G018082F03AtanRatio = q11EdgeS001G018082F03AtanUp := by
  have hBridge1 : q11EdgeS001G018082F03AtanRatio = N3.frac (514094385850000000000) (29565764757240587501421) := rfl
  have hInt2 : 0 < (29565764757240587501421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19118489228 : Int)-1) * 29565764757240587501421 < (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17116078976531764308432 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 ≤ (19118489228 : Int) * 29565764757240587501421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12449685780708823192988 rfl
  have hBridge5 : (rup q11EdgeS001G018082F03AtanRatio) = N3.frac (19118489228) 1099511627776 := root129_rup_cert (19118489228 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082F03AtanUp = N3.frac (4779622307) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19118489228 : Int) * 274877906944 = (4779622307 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082F03AtanRatio) = q11EdgeS001G018082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082F03AtanH0 : Rat := ((8946594237826677730848435364094949837146561903399553893144448722107115753144554971036195501645022235597254558492449364397053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G018082F03AtanH1 : Rat := ((2466617575413803615605057436025529349433801977000293269298594349381121345944038799420968263265395803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G018082F03AtanH2 : Rat := ((1224160647498390580152136760996631000270065684325462606853598267993358710413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G018082F03AtanH3 : Rat := ((144654645560835047709230766715048032090919442531599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G018082F03AtanH4 : Rat := ((13294894366088014686250175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G018082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082F03AtanP1 : Rat := ((365516630322915057529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G018082F03AtanP2 : Rat := ((133602407042618547312786548918957379585841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G018082F03AtanP3 : Rat := ((48833901625248426745445338230498321301309893023490936708846889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G018082F03AtanP4 : Rat := ((17849603167581530009479670200644133256138235168957328270098417629011461084687677281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G018082F03AtanP5 : Rat := ((6524326802415631733038287496059835035251521796366983545050490073373828066215288137840949080191501298649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G018082F03AtanP6 : Rat := ((2384749947944440935121254843773865757190870440614100972510950226114229730215582095747463774123418663404804309060120044978321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G018082F03AtanH6_exact : hsum (-q11EdgeS001G018082F03AtanDown ^ 2) 6 0 = q11EdgeS001G018082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge8 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (-365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082F03AtanH5_exact : hsum (-q11EdgeS001G018082F03AtanDown ^ 2) 5 1 = q11EdgeS001G018082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge8 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (-365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-365516630322915057529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH6)) = q11EdgeS001G018082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F03AtanDown ^ 2) 5 0 q11EdgeS001G018082F03AtanH6 q11EdgeS001G018082F03AtanH5 q11EdgeS001G018082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5d7d0c7b5c24b5d3 : q11EdgeS001G018082F03AtanH4 = N3.frac (13294894366088014686250175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanH4_exact : hsum (-q11EdgeS001G018082F03AtanDown ^ 2) 4 2 = q11EdgeS001G018082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge8 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (-365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F03AtanH4 = N3.frac (13294894366088014686250175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d7d0c7b5c24b5d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-365516630322915057529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-365516630322915057529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH5) = N3.frac (-365516630322915057529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-365516630322915057529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294894366088014686250175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH5)) = N3.frac (13294894366088014686250175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294894366088014686250175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294894366088014686250175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH5)) = q11EdgeS001G018082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F03AtanDown ^ 2) 4 1 q11EdgeS001G018082F03AtanH5 q11EdgeS001G018082F03AtanH4 q11EdgeS001G018082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e7eef95ae291fa4 : q11EdgeS001G018082F03AtanH3 = N3.frac (144654645560835047709230766715048032090919442531599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanH3_exact : hsum (-q11EdgeS001G018082F03AtanDown ^ 2) 3 3 = q11EdgeS001G018082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge8 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (-365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F03AtanH3 = N3.frac (144654645560835047709230766715048032090919442531599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e7eef95ae291fa4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F03AtanH4 = N3.frac (13294894366088014686250175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d7d0c7b5c24b5d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-365516630322915057529 : Int) * (13294894366088014686250175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4859504989191598990575960551998122145411317575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH4) = N3.frac (-4859504989191598990575960551998122145411317575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4859504989191598990575960551998122145411317575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144654645560835047709230766715048032090919442531599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH4)) = N3.frac (144654645560835047709230766715048032090919442531599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144654645560835047709230766715048032090919442531599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144654645560835047709230766715048032090919442531599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH4)) = q11EdgeS001G018082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F03AtanDown ^ 2) 3 2 q11EdgeS001G018082F03AtanH4 q11EdgeS001G018082F03AtanH3 q11EdgeS001G018082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_445342772495767e : q11EdgeS001G018082F03AtanH2 = N3.frac (1224160647498390580152136760996631000270065684325462606853598267993358710413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanH2_exact : hsum (-q11EdgeS001G018082F03AtanDown ^ 2) 2 4 = q11EdgeS001G018082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge8 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (-365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F03AtanH2 = N3.frac (1224160647498390580152136760996631000270065684325462606853598267993358710413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_445342772495767e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F03AtanH3 = N3.frac (144654645560835047709230766715048032090919442531599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e7eef95ae291fa4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-365516630322915057529 : Int) * (144654645560835047709230766715048032090919442531599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-52873678605952049817681403642306239676131241868266224934965900485358871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH3) = N3.frac (-52873678605952049817681403642306239676131241868266224934965900485358871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-52873678605952049817681403642306239676131241868266224934965900485358871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224160647498390580152136760996631000270065684325462606853598267993358710413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH3)) = N3.frac (1224160647498390580152136760996631000270065684325462606853598267993358710413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224160647498390580152136760996631000270065684325462606853598267993358710413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224160647498390580152136760996631000270065684325462606853598267993358710413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH3)) = q11EdgeS001G018082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F03AtanDown ^ 2) 2 3 q11EdgeS001G018082F03AtanH3 q11EdgeS001G018082F03AtanH2 q11EdgeS001G018082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb2c44da5170d1c6 : q11EdgeS001G018082F03AtanH1 = N3.frac (2466617575413803615605057436025529349433801977000293269298594349381121345944038799420968263265395803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanH1_exact : hsum (-q11EdgeS001G018082F03AtanDown ^ 2) 1 5 = q11EdgeS001G018082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge8 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (-365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F03AtanH1 = N3.frac (2466617575413803615605057436025529349433801977000293269298594349381121345944038799420968263265395803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb2c44da5170d1c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F03AtanH2 = N3.frac (1224160647498390580152136760996631000270065684325462606853598267993358710413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_445342772495767e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-365516630322915057529 : Int) * (1224160647498390580152136760996631000270065684325462606853598267993358710413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-447451074847529561192634600303342932321746321640679990238707653542437332601035855552947146349477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH2) = N3.frac (-447451074847529561192634600303342932321746321640679990238707653542437332601035855552947146349477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-447451074847529561192634600303342932321746321640679990238707653542437332601035855552947146349477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466617575413803615605057436025529349433801977000293269298594349381121345944038799420968263265395803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH2)) = N3.frac (2466617575413803615605057436025529349433801977000293269298594349381121345944038799420968263265395803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466617575413803615605057436025529349433801977000293269298594349381121345944038799420968263265395803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466617575413803615605057436025529349433801977000293269298594349381121345944038799420968263265395803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH2)) = q11EdgeS001G018082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F03AtanDown ^ 2) 1 4 q11EdgeS001G018082F03AtanH2 q11EdgeS001G018082F03AtanH1 q11EdgeS001G018082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_703469db304d84ad : q11EdgeS001G018082F03AtanH0 = N3.frac (8946594237826677730848435364094949837146561903399553893144448722107115753144554971036195501645022235597254558492449364397053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanH0_exact : hsum (-q11EdgeS001G018082F03AtanDown ^ 2) 0 6 = q11EdgeS001G018082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge8 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (-365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F03AtanH0 = N3.frac (8946594237826677730848435364094949837146561903399553893144448722107115753144554971036195501645022235597254558492449364397053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_703469db304d84ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F03AtanH1 = N3.frac (2466617575413803615605057436025529349433801977000293269298594349381121345944038799420968263265395803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb2c44da5170d1c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-365516630322915057529 : Int) * (2466617575413803615605057436025529349433801977000293269298594349381121345944038799420968263265395803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-901589744460532309324566895486307405868668753705578813785948306228257143799768355525647470655350328149932393120700150787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH1) = N3.frac (-901589744460532309324566895486307405868668753705578813785948306228257143799768355525647470655350328149932393120700150787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-901589744460532309324566895486307405868668753705578813785948306228257143799768355525647470655350328149932393120700150787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946594237826677730848435364094949837146561903399553893144448722107115753144554971036195501645022235597254558492449364397053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH1)) = N3.frac (8946594237826677730848435364094949837146561903399553893144448722107115753144554971036195501645022235597254558492449364397053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946594237826677730848435364094949837146561903399553893144448722107115753144554971036195501645022235597254558492449364397053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946594237826677730848435364094949837146561903399553893144448722107115753144554971036195501645022235597254558492449364397053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082F03AtanDown ^ 2)) * q11EdgeS001G018082F03AtanH1)) = q11EdgeS001G018082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F03AtanDown ^ 2) 0 5 q11EdgeS001G018082F03AtanH1 q11EdgeS001G018082F03AtanH0 q11EdgeS001G018082F03AtanH1_exact hBridge33
theorem q11EdgeS001G018082F03AtanP0_exact : (q11EdgeS001G018082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G018082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b1efc81bf2159652 : q11EdgeS001G018082F03AtanP1 = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanP1_exact : (q11EdgeS001G018082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G018082F03AtanP1 = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1efc81bf2159652
  have hBridge2 : q11EdgeS001G018082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge10 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (365516630322915057529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F03AtanP0 * (q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (365516630322915057529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (365516630322915057529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F03AtanP0 * (q11EdgeS001G018082F03AtanDown ^ 2)) = q11EdgeS001G018082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F03AtanDown ^ 2) 0 q11EdgeS001G018082F03AtanP0 q11EdgeS001G018082F03AtanP1 q11EdgeS001G018082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_121a622fd2243f11 : q11EdgeS001G018082F03AtanP2 = N3.frac (133602407042618547312786548918957379585841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanP2_exact : (q11EdgeS001G018082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G018082F03AtanP2 = N3.frac (133602407042618547312786548918957379585841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_121a622fd2243f11
  have hBridge2 : q11EdgeS001G018082F03AtanP1 = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1efc81bf2159652
  have hBridge3 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge10 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (365516630322915057529 : Int) * (365516630322915057529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (133602407042618547312786548918957379585841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F03AtanP1 * (q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (133602407042618547312786548918957379585841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133602407042618547312786548918957379585841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (133602407042618547312786548918957379585841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F03AtanP1 * (q11EdgeS001G018082F03AtanDown ^ 2)) = q11EdgeS001G018082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F03AtanDown ^ 2) 1 q11EdgeS001G018082F03AtanP1 q11EdgeS001G018082F03AtanP2 q11EdgeS001G018082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3bd8f89ec16bcadc : q11EdgeS001G018082F03AtanP3 = N3.frac (48833901625248426745445338230498321301309893023490936708846889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanP3_exact : (q11EdgeS001G018082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G018082F03AtanP3 = N3.frac (48833901625248426745445338230498321301309893023490936708846889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3bd8f89ec16bcadc
  have hBridge2 : q11EdgeS001G018082F03AtanP2 = N3.frac (133602407042618547312786548918957379585841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_121a622fd2243f11
  have hBridge3 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge10 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133602407042618547312786548918957379585841 : Int) * (365516630322915057529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (48833901625248426745445338230498321301309893023490936708846889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F03AtanP2 * (q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (48833901625248426745445338230498321301309893023490936708846889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48833901625248426745445338230498321301309893023490936708846889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (48833901625248426745445338230498321301309893023490936708846889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F03AtanP2 * (q11EdgeS001G018082F03AtanDown ^ 2)) = q11EdgeS001G018082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F03AtanDown ^ 2) 2 q11EdgeS001G018082F03AtanP2 q11EdgeS001G018082F03AtanP3 q11EdgeS001G018082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dc874edad8ef45d4 : q11EdgeS001G018082F03AtanP4 = N3.frac (17849603167581530009479670200644133256138235168957328270098417629011461084687677281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanP4_exact : (q11EdgeS001G018082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G018082F03AtanP4 = N3.frac (17849603167581530009479670200644133256138235168957328270098417629011461084687677281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc874edad8ef45d4
  have hBridge2 : q11EdgeS001G018082F03AtanP3 = N3.frac (48833901625248426745445338230498321301309893023490936708846889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3bd8f89ec16bcadc
  have hBridge3 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge10 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48833901625248426745445338230498321301309893023490936708846889 : Int) * (365516630322915057529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17849603167581530009479670200644133256138235168957328270098417629011461084687677281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F03AtanP3 * (q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (17849603167581530009479670200644133256138235168957328270098417629011461084687677281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17849603167581530009479670200644133256138235168957328270098417629011461084687677281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17849603167581530009479670200644133256138235168957328270098417629011461084687677281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F03AtanP3 * (q11EdgeS001G018082F03AtanDown ^ 2)) = q11EdgeS001G018082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F03AtanDown ^ 2) 3 q11EdgeS001G018082F03AtanP3 q11EdgeS001G018082F03AtanP4 q11EdgeS001G018082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_227f9418a87bcc53 : q11EdgeS001G018082F03AtanP5 = N3.frac (6524326802415631733038287496059835035251521796366983545050490073373828066215288137840949080191501298649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanP5_exact : (q11EdgeS001G018082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G018082F03AtanP5 = N3.frac (6524326802415631733038287496059835035251521796366983545050490073373828066215288137840949080191501298649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_227f9418a87bcc53
  have hBridge2 : q11EdgeS001G018082F03AtanP4 = N3.frac (17849603167581530009479670200644133256138235168957328270098417629011461084687677281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc874edad8ef45d4
  have hBridge3 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge10 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17849603167581530009479670200644133256138235168957328270098417629011461084687677281 : Int) * (365516630322915057529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6524326802415631733038287496059835035251521796366983545050490073373828066215288137840949080191501298649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F03AtanP4 * (q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (6524326802415631733038287496059835035251521796366983545050490073373828066215288137840949080191501298649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6524326802415631733038287496059835035251521796366983545050490073373828066215288137840949080191501298649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6524326802415631733038287496059835035251521796366983545050490073373828066215288137840949080191501298649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F03AtanP4 * (q11EdgeS001G018082F03AtanDown ^ 2)) = q11EdgeS001G018082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F03AtanDown ^ 2) 4 q11EdgeS001G018082F03AtanP4 q11EdgeS001G018082F03AtanP5 q11EdgeS001G018082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e6b351da6b565c7 : q11EdgeS001G018082F03AtanP6 = N3.frac (2384749947944440935121254843773865757190870440614100972510950226114229730215582095747463774123418663404804309060120044978321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanP6_exact : (q11EdgeS001G018082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G018082F03AtanP6 = N3.frac (2384749947944440935121254843773865757190870440614100972510950226114229730215582095747463774123418663404804309060120044978321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1e6b351da6b565c7
  have hBridge2 : q11EdgeS001G018082F03AtanP5 = N3.frac (6524326802415631733038287496059835035251521796366983545050490073373828066215288137840949080191501298649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_227f9418a87bcc53
  have hBridge3 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19118489227 : Int) * (19118489227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (365516630322915057529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F03AtanDown ^ 2) = (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanDown) := pow_two q11EdgeS001G018082F03AtanDown
  have hBridge10 : (q11EdgeS001G018082F03AtanDown ^ 2) = N3.frac (365516630322915057529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6524326802415631733038287496059835035251521796366983545050490073373828066215288137840949080191501298649 : Int) * (365516630322915057529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2384749947944440935121254843773865757190870440614100972510950226114229730215582095747463774123418663404804309060120044978321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F03AtanP5 * (q11EdgeS001G018082F03AtanDown ^ 2)) = N3.frac (2384749947944440935121254843773865757190870440614100972510950226114229730215582095747463774123418663404804309060120044978321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2384749947944440935121254843773865757190870440614100972510950226114229730215582095747463774123418663404804309060120044978321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2384749947944440935121254843773865757190870440614100972510950226114229730215582095747463774123418663404804309060120044978321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F03AtanP5 * (q11EdgeS001G018082F03AtanDown ^ 2)) = q11EdgeS001G018082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F03AtanDown ^ 2) 5 q11EdgeS001G018082F03AtanP5 q11EdgeS001G018082F03AtanP6 q11EdgeS001G018082F03AtanP5_exact hBridge19
def q11EdgeS001G018082F03AtanSeries : QI := ⟨((2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773 : Rat) / (45045 * 2 ^ 520)), ((2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G018082F03AtanShifted : QI := ⟨((2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773 : Rat) / (45045 * 2 ^ 520)), ((2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G018082F03AtanPositive : QI := ⟨((4581002106834606541901267150096340720470949882449243397215821849132680881482149343681516658748938126537921642945260454223791631663838263269773605341799072007217129362688968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4581002106837288639607534733080887976281797816577995495751439366286576241004976874832147193608343751720270931149793497970329061865232070855286823020797354883185556882695780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G018082F03AtanValue : QI := ⟨((1707992263415 : Rat) / 1099511627776), ((1707992263417 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aab806cf41a5518b : q11EdgeS001G018082F03AtanSeries.lo = N3.frac (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c6024955429da86 : q11EdgeS001G018082F03AtanSeries.hi = N3.frac (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanSeries_exact : atser q11EdgeS001G018082F03AtanRatio = q11EdgeS001G018082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082F03AtanRatio q11EdgeS001G018082F03AtanDown q11EdgeS001G018082F03AtanUp q11EdgeS001G018082F03AtanH0 q11EdgeS001G018082F03AtanP6 q11EdgeS001G018082F03AtanSeries
    q11EdgeS001G018082F03AtanDown_exact q11EdgeS001G018082F03AtanUp_exact q11EdgeS001G018082F03AtanH0_exact q11EdgeS001G018082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F03AtanDown = N3.frac (19118489227) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082F03AtanUp = N3.frac (4779622307) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G018082F03AtanH0 = N3.frac (8946594237826677730848435364094949837146561903399553893144448722107115753144554971036195501645022235597254558492449364397053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_703469db304d84ad
  have hBridge7 : q11EdgeS001G018082F03AtanP6 = N3.frac (2384749947944440935121254843773865757190870440614100972510950226114229730215582095747463774123418663404804309060120044978321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1e6b351da6b565c7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19118489227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19118489227 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19118489227 : Int) * (8946594237826677730848435364094949837146561903399553893144448722107115753144554971036195501645022235597254558492449364397053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (171045365554229614090426617078255121066591948170232985782688052048458809266536165587464800725266218389441567187314534534068055131048031 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanH0) = N3.frac (171045365554229614090426617078255121066591948170232985782688052048458809266536165587464800725266218389441567187314534534068055131048031) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19118489227 : Int) * (2384749947944440935121254843773865757190870440614100972510950226114229730215582095747463774123418663404804309060120044978321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (45592816188864604812653516669412220502997854301633432707240825037498115168529722685081968678151341084715490322809083575244785487047867 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanP6) = N3.frac (45592816188864604812653516669412220502997854301633432707240825037498115168529722685081968678151341084715490322809083575244785487047867) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (45592816188864604812653516669412220502997854301633432707240825037498115168529722685081968678151341084715490322809083575244785487047867 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (45592816188864604812653516669412220502997854301633432707240825037498115168529722685081968678151341084715490322809083575244785487047867 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanP6) / (13 : Rat)) = N3.frac (45592816188864604812653516669412220502997854301633432707240825037498115168529722685081968678151341084715490322809083575244785487047867) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((171045365554229614090426617078255121066591948170232985782688052048458809266536165587464800725266218389441567187314534534068055131048031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (45592816188864604812653516669412220502997854301633432707240825037498115168529722685081968678151341084715490322809083575244785487047867 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanH0) - ((q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanP6) / (13 : Rat))) = N3.frac (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((171045365554229614090426617078255121066591948170232985782688052048458809266536165587464800725266218389441567187314534534068055131048031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (45592816188864604812653516669412220502997854301633432707240825037498115168529722685081968678151341084715490322809083575244785487047867 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2688155063671101660951216490292268111088999049817500396352168220432711926366140820872578961578924357681055165485882356722314638793671425353212507506744409272083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanH0) + ((q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanP6) / (13 : Rat))) = N3.frac (2688155063671101660951216490292268111088999049817500396352168220432711926366140820872578961578924357681055165485882356722314638793671425353212507506744409272083) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4779622307 : Int) * 1099511627776 - (19118489227 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G018082F03AtanUp - q11EdgeS001G018082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2688155063671101660951216490292268111088999049817500396352168220432711926366140820872578961578924357681055165485882356722314638793671425353212507506744409272083 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanH0) + ((q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G018082F03AtanUp - q11EdgeS001G018082F03AtanDown)) = N3.frac (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082F03AtanSeries.lo = N3.frac (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aab806cf41a5518b
  have hBridge52 : q11EdgeS001G018082F03AtanSeries.hi = N3.frac (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c6024955429da86
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanH0) - ((q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanP6) / (13 : Rat))) = q11EdgeS001G018082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanH0) + ((q11EdgeS001G018082F03AtanDown * q11EdgeS001G018082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G018082F03AtanUp - q11EdgeS001G018082F03AtanDown)) = q11EdgeS001G018082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_32ba9bb0063ac1d0 : q11EdgeS001G018082F03AtanShifted.lo = N3.frac (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28db06f6d66f2c72 : q11EdgeS001G018082F03AtanShifted.hi = N3.frac (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanShifted_exact : atanS q11EdgeS001G018082F03AtanReduced = q11EdgeS001G018082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082F03AtanReduced q11EdgeS001G018082F03AtanRatio q11EdgeS001G018082F03AtanIndex q11EdgeS001G018082F03AtanSeries q11EdgeS001G018082F03AtanShifted
    q11EdgeS001G018082F03AtanIndex_exact q11EdgeS001G018082F03AtanRatio_exact q11EdgeS001G018082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F03AtanSeries.lo = N3.frac (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aab806cf41a5518b
  have hBridge5 : q11EdgeS001G018082F03AtanSeries.hi = N3.frac (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c6024955429da86
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082F03AtanSeries.lo) = N3.frac (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082F03AtanSeries.hi) = N3.frac (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082F03AtanShifted.lo = N3.frac (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32ba9bb0063ac1d0
  have hBridge17 : q11EdgeS001G018082F03AtanShifted.hi = N3.frac (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28db06f6d66f2c72
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082F03AtanSeries.lo) = q11EdgeS001G018082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082F03AtanSeries.hi) = q11EdgeS001G018082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5459b53f386060a0 : q11EdgeS001G018082F03AtanPositive.lo = N3.frac (4581002106834606541901267150096340720470949882449243397215821849132680881482149343681516658748938126537921642945260454223791631663838263269773605341799072007217129362688968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b543195476ce4148 : q11EdgeS001G018082F03AtanPositive.hi = N3.frac (4581002106837288639607534733080887976281797816577995495751439366286576241004976874832147193608343751720270931149793497970329061865232070855286823020797354883185556882695780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F03AtanPositive_exact : atanP q11EdgeS001G018082F03AtanMagnitude = q11EdgeS001G018082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082F03AtanMagnitude q11EdgeS001G018082F03AtanReduced q11EdgeS001G018082F03AtanShifted q11EdgeS001G018082F03AtanPositive
    q11EdgeS001G018082F03AtanReduced_exact q11EdgeS001G018082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F03AtanMagnitude = N3.frac (29565764757240587501421) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (1 : Int) * 514094385850000000000 < (29565764757240587501421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29051670371390587501420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082F03AtanShifted.lo = N3.frac (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32ba9bb0063ac1d0
  have hBridge24 : q11EdgeS001G018082F03AtanShifted.hi = N3.frac (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28db06f6d66f2c72
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2688155063811720824400200360354852158305032226059945999688511845923162651612465690847715303937243546093550161326776760834678400121996879417686048318366250250003 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4581002106834606541901267150096340720470949882449243397215821849132680881482149343681516658748938126537921642945260454223791631663838263269773605341799072007217129362688968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082F03AtanShifted.hi) = N3.frac (4581002106834606541901267150096340720470949882449243397215821849132680881482149343681516658748938126537921642945260454223791631663838263269773605341799072007217129362688968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2688155063671101660950900532076079279377647360946981369664082445302401606677479641955069099640806446702847547442942767928597560445734358404036061143319167553773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4581002106837288639607534733080887976281797816577995495751439366286576241004976874832147193608343751720270931149793497970329061865232070855286823020797354883185556882695780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082F03AtanShifted.lo) = N3.frac (4581002106837288639607534733080887976281797816577995495751439366286576241004976874832147193608343751720270931149793497970329061865232070855286823020797354883185556882695780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082F03AtanPositive.lo = N3.frac (4581002106834606541901267150096340720470949882449243397215821849132680881482149343681516658748938126537921642945260454223791631663838263269773605341799072007217129362688968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5459b53f386060a0
  have hBridge46 : q11EdgeS001G018082F03AtanPositive.hi = N3.frac (4581002106837288639607534733080887976281797816577995495751439366286576241004976874832147193608343751720270931149793497970329061865232070855286823020797354883185556882695780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b543195476ce4148
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4581002106834606541901267150096340720470949882449243397215821849132680881482149343681516658748938126537921642945260454223791631663838263269773605341799072007217129362688968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4581002106834606541901267150096340720470949882449243397215821849132680881482149343681516658748938126537921642945260454223791631663838263269773605341799072007217129362688968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082F03AtanShifted.hi) = q11EdgeS001G018082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4581002106837288639607534733080887976281797816577995495751439366286576241004976874832147193608343751720270931149793497970329061865232070855286823020797354883185556882695780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4581002106837288639607534733080887976281797816577995495751439366286576241004976874832147193608343751720270931149793497970329061865232070855286823020797354883185556882695780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082F03AtanShifted.lo) = q11EdgeS001G018082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082F03AtanValue_exact : atanI q11EdgeS001G018082F03AtanArgument = q11EdgeS001G018082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082F03AtanArgument q11EdgeS001G018082F03AtanMagnitude q11EdgeS001G018082F03AtanPositive q11EdgeS001G018082F03AtanValue
    q11EdgeS001G018082F03AtanMagnitude_exact q11EdgeS001G018082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F03AtanArgument = N3.frac (29565764757240587501421) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (0 : Int) * 514094385850000000000 ≤ (29565764757240587501421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29565764757240587501421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082F03AtanPositive.lo = N3.frac (4581002106834606541901267150096340720470949882449243397215821849132680881482149343681516658748938126537921642945260454223791631663838263269773605341799072007217129362688968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5459b53f386060a0
  have hBridge10 : q11EdgeS001G018082F03AtanPositive.hi = N3.frac (4581002106837288639607534733080887976281797816577995495751439366286576241004976874832147193608343751720270931149793497970329061865232070855286823020797354883185556882695780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b543195476ce4148
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707992263415 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4581002106834606541901267150096340720470949882449243397215821849132680881482149343681516658748938126537921642945260454223791631663838263269773605341799072007217129362688968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1183241554131065782398756005841550379540918667719095233990913054476659110960347774360666976679713534422162717674306720796911360476542996417606533097674389440112748749737951232 rfl
  have hInt13 : (4581002106834606541901267150096340720470949882449243397215821849132680881482149343681516658748938126537921642945260454223791631663838263269773605341799072007217129362688968057 : Int) * 1099511627776 < ((1707992263415 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1765756044522568428296126592030433696691054151561101834854584139041147826220623532133671049496693520755071096056212147175292465945645154184137137407594448959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G018082F03AtanPositive.lo) = N3.frac (1707992263415) 1099511627776 := root129_rdn_cert (1707992263415 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707992263417 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4581002106837288639607534733080887976281797816577995495751439366286576241004976874832147193608343751720270931149793497970329061865232070855286823020797354883185556882695780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1183241570349977656464586898948853116019990072911660364364505309075693579316502099900919198599109176806012255678975297271196416408529132414685516657358005945878453218101428223 rfl
  have hInt17 : (4581002106837288639607534733080887976281797816577995495751439366286576241004976874832147193608343751720270931149793497970329061865232070855286823020797354883185556882695780999 : Int) * 1099511627776 ≤ (1707992263417 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1765756028303656554230295698923130960211982746368536704480991884442113357864469206593418827577297878371221558051543570701007410013659018187058153847910832454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G018082F03AtanPositive.hi) = N3.frac (1707992263417) 1099511627776 := root129_rup_cert (1707992263417 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082F03AtanValue.lo = N3.frac (1707992263415) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G018082F03AtanValue.hi = N3.frac (1707992263417) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707992263415 : Int) * 1099511627776 = (1707992263415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082F03AtanPositive.lo) = q11EdgeS001G018082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707992263417 : Int) * 1099511627776 = (1707992263417 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082F03AtanPositive.hi) = q11EdgeS001G018082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082F03 : EV := ⟨⟨((5205901304223 : Rat) / 1099511627776), ((2602950652115 : Rat) / 549755813888)⟩, ⟨((3903962131513 : Rat) / 2199023255552), ((3903962131515 : Rat) / 2199023255552)⟩, ⟨((1707992263415 : Rat) / 1099511627776), ((1707992263417 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G018082F03AtU_exact : edge q11EdgeS001G018082F03U q11EdgeS001G018082Y = q11EdgeS001G018082F03 := by
  refine q11Edge082_exact q11EdgeS001G018082F03U q11EdgeS001G018082Y q11EdgeS001G018082F03LogArgument q11EdgeS001G018082F03AtanArgument q11EdgeS001G018082F03LogValue q11EdgeS001G018082F03AtanValue q11EdgeS001G018082F03
    q11EdgeS001G018082F03LogArgument_exact q11EdgeS001G018082F03AtanArgument_exact q11EdgeS001G018082F03LogValue_exact q11EdgeS001G018082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F03U = N3.frac (29565764757240587501421) (5010079633781296645000) := rfl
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
  have hInt18 : (0 : Int) * 5010079633781296645000 ≤ (29565764757240587501421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29565764757240587501421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082F03LogValue.lo = N3.frac (3903962131513) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G018082F03LogValue.hi = N3.frac (3903962131515) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3903962131513 : Int) * (2199023255552 : Int) = (3903962131513 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.lo) = N3.frac (3903962131513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3903962131515 : Int) * (2199023255552 : Int) = (3903962131515 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.hi) = N3.frac (3903962131515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082F03AtanValue.lo = N3.frac (1707992263415) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G018082F03AtanValue.hi = N3.frac (1707992263417) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3903962131513 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704938875961 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.lo) - (1 : Rat)) = N3.frac (1704938875961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29565764757240587501421 : Int) * (1704938875961 : Int) * (11017281626852518864255755223040000 : Int) = (50407821732137115290719985230240581 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.lo) - (1 : Rat))) = N3.frac (50407821732137115290719985230240581) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (1707992263415 : Int) * (8607251270978530362699808768 : Int) = (1371983177651384138558984375 : Int) * 1002015926756259329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082F03AtanValue.lo) = N3.frac (1371983177651384138558984375) (8607251270978530362699808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50407821732137115290719985230240581 : Int) * 8607251270978530362699808768 + (1371983177651384138558984375 : Int) * 11017281626852518864255755223040000) * (11017281626852518864255755223040000 : Int) = (52163960199530886988075485230240581 : Int) * 11017281626852518864255755223040000 * 8607251270978530362699808768 := rfl
  have hBridge57 : ((q11EdgeS001G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F03AtanValue.lo)) = N3.frac (52163960199530886988075485230240581) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3903962131515 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704938875963 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.hi) - (1 : Rat)) = N3.frac (1704938875963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29565764757240587501421 : Int) * (1704938875963 : Int) * (11017281626852518864255755223040000 : Int) = (50407821732196246820234466405243423 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.hi) - (1 : Rat))) = N3.frac (50407821732196246820234466405243423) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (1707992263417 : Int) * (8607251270978530362699808768 : Int) = (1371983177652990683514765625 : Int) * 1002015926756259329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082F03AtanValue.hi) = N3.frac (1371983177652990683514765625) (8607251270978530362699808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8607251270978530362699808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11017281626852518864255755223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50407821732196246820234466405243423 : Int) * 8607251270978530362699808768 + (1371983177652990683514765625 : Int) * 11017281626852518864255755223040000) * (11017281626852518864255755223040000 : Int) = (52163960199592074895133366405243423 : Int) * 11017281626852518864255755223040000 * 8607251270978530362699808768 := rfl
  have hBridge77 : ((q11EdgeS001G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F03AtanValue.hi)) = N3.frac (52163960199592074895133366405243423) (11017281626852518864255755223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11017281626852518864255755223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5205901304223 : Int) * 11017281626852518864255755223040000 ≤ (52163960199530886988075485230240581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5060129946227855205087096504057856 rfl
  have hInt80 : (52163960199530886988075485230240581 : Int) * 1099511627776 < ((5205901304223 : Int)+1) * 11017281626852518864255755223040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5957151680624663659168658718982143 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F03AtanValue.lo))) = N3.frac (5205901304223) 1099511627776 := root129_rdn_cert (5205901304223 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11017281626852518864255755223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5205901304230 : Int)-1) * 11017281626852518864255755223040000 < (52163960199592074895133366405243423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6233255474530271796514894011957247 rfl
  have hInt84 : (52163960199592074895133366405243423 : Int) * 1099511627776 ≤ (5205901304230 : Int) * 11017281626852518864255755223040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4784026152322247067740861211082752 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F03AtanValue.hi))) = N3.frac (5205901304230) 1099511627776 := root129_rup_cert (5205901304230 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082F03.g.lo = N3.frac (5205901304223) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5205901304223 : Int) * 1099511627776 = (5205901304223 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F03AtanValue.lo))) = q11EdgeS001G018082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082F03.g.hi = N3.frac (2602950652115) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5205901304230 : Int) * 549755813888 = (2602950652115 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F03AtanValue.hi))) = q11EdgeS001G018082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082F03.l.lo = N3.frac (3903962131513) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3903962131513 : Int) * 2199023255552 = (3903962131513 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.lo) = q11EdgeS001G018082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082F03.l.hi = N3.frac (3903962131515) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3903962131515 : Int) * 2199023255552 = (3903962131515 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F03LogValue.hi) = q11EdgeS001G018082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082F03.a.lo = N3.frac (1707992263415) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1707992263415 : Int) * 1099511627776 = (1707992263415 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G018082F03AtanValue.lo = q11EdgeS001G018082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082F03.a.hi = N3.frac (1707992263417) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1707992263417 : Int) * 1099511627776 = (1707992263417 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G018082F03AtanValue.hi = q11EdgeS001G018082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082F03_exact : edge (q11EdgeS001G018082X + frequencyEdge 3) q11EdgeS001G018082Y = q11EdgeS001G018082F03 := by
  rw [q11EdgeS001G018082F03U_exact]
  exact q11EdgeS001G018082F03AtU_exact

end Li2Lean.P0.Q11Data
end
