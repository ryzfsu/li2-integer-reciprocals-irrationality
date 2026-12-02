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
def q11EdgeS001G018082F04U : Rat := ((34575844391021884146421 : Rat) / 5010079633781296645000)
def q11EdgeS001G018082F04LogArgument : Rat := ((1195753308389721975243787690065086575767109241 : Rat) / 25100897936830131506501887017488256025000000)
def q11EdgeS001G018082F04AtanArgument : Rat := ((34575844391021884146421 : Rat) / 514094385850000000000)
theorem q11EdgeS001G018082F04U_exact : q11EdgeS001G018082X + frequencyEdge 4 = q11EdgeS001G018082F04U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 2 + (9 : Int) * 5010079633781296645000) * (5010079633781296645000 : Int) = (34575844391021884146421 : Int) * 5010079633781296645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G018082X + frequencyEdge 4) = N3.frac (34575844391021884146421) (5010079633781296645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082F04U = N3.frac (34575844391021884146421) (5010079633781296645000) := rfl
  have hInt9 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34575844391021884146421 : Int) * 5010079633781296645000 = (34575844391021884146421 : Int) * 5010079633781296645000 := rfl
  have hBridge12 : (q11EdgeS001G018082X + frequencyEdge 4) = q11EdgeS001G018082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082F04LogArgument_exact : q11EdgeS001G018082F04U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082F04LogArgument := by
  have hBridge1 : q11EdgeS001G018082F04U = N3.frac (34575844391021884146421) (5010079633781296645000) := rfl
  have hInt2 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34575844391021884146421 : Int) * (34575844391021884146421 : Int) * (25100897936830131506501887017488256025000000 : Int) = (1195489015352159486563565190065086575767109241 : Int) * 5010079633781296645000 * 5010079633781296645000 := rfl
  have hBridge6 : (q11EdgeS001G018082F04U * q11EdgeS001G018082F04U) = N3.frac (1195489015352159486563565190065086575767109241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04U ^ 2) = (q11EdgeS001G018082F04U * q11EdgeS001G018082F04U) := pow_two q11EdgeS001G018082F04U
  have hBridge8 : (q11EdgeS001G018082F04U ^ 2) = N3.frac (1195489015352159486563565190065086575767109241) (25100897936830131506501887017488256025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1195489015352159486563565190065086575767109241 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 25100897936830131506501887017488256025000000) * (25100897936830131506501887017488256025000000 : Int) = (1195753308389721975243787690065086575767109241 : Int) * 25100897936830131506501887017488256025000000 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082F04U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (1195753308389721975243787690065086575767109241) (25100897936830131506501887017488256025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082F04LogArgument = N3.frac (1195753308389721975243787690065086575767109241) (25100897936830131506501887017488256025000000) := rfl
  have hInt23 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1195753308389721975243787690065086575767109241 : Int) * 25100897936830131506501887017488256025000000 = (1195753308389721975243787690065086575767109241 : Int) * 25100897936830131506501887017488256025000000 := rfl
  have hBridge26 : ((q11EdgeS001G018082F04U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082F04AtanArgument_exact : q11EdgeS001G018082F04U / q11EdgeS001G018082Y = q11EdgeS001G018082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G018082F04U = N3.frac (34575844391021884146421) (5010079633781296645000) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34575844391021884146421 : Int) * 1002015926756259329 * (514094385850000000000 : Int) = (34575844391021884146421 : Int) * 5010079633781296645000 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082F04U / q11EdgeS001G018082Y) = N3.frac (34575844391021884146421) (514094385850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082F04AtanArgument = N3.frac (34575844391021884146421) (514094385850000000000) := rfl
  have hInt10 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34575844391021884146421 : Int) * 514094385850000000000 = (34575844391021884146421 : Int) * 514094385850000000000 := rfl
  have hBridge13 : (q11EdgeS001G018082F04U / q11EdgeS001G018082Y) = q11EdgeS001G018082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082F04LogK : Int := 6
def q11EdgeS001G018082F04LogDown : Rat := ((818412371787 : Rat) / 1099511627776)
def q11EdgeS001G018082F04LogUp : Rat := ((204603092947 : Rat) / 274877906944)
def q11EdgeS001G018082F04LogY : Rat := ((-281099255989 : Rat) / 1917923999563)
theorem q11EdgeS001G018082F04LogK_exact : logRed q11EdgeS001G018082F04LogArgument = q11EdgeS001G018082F04LogK := by
  have hBridge1 : q11EdgeS001G018082F04LogArgument = N3.frac (1195753308389721975243787690065086575767109241) (25100897936830131506501887017488256025000000) := rfl
  have hInt2 : (25100897936830131506501887017488256025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11231960084813071264437623037874135187604361 : Int) * 1195753308389721975243787690065086575767109241 + (-535066652392939179431827384131400578558288199 : Int) * 25100897936830131506501887017488256025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082F04LogArgument.num = (1195753308389721975243787690065086575767109241 : Int) ∧ q11EdgeS001G018082F04LogArgument.den = (25100897936830131506501887017488256025000000 : Nat) := N3.canonical hInt2 (11231960084813071264437623037874135187604361) (-535066652392939179431827384131400578558288199) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1195753308389721975243787690065086575767109241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1195753308389721975243787690065086575767109241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1195753308389721975243787690065086575767109241 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1195753308389721975243787690065086575767109241 : Int) * 1 * (803228733978564208208060384559624192800000000 : Int) = (1195753308389721975243787690065086575767109241 : Int) * 25100897936830131506501887017488256025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082F04LogArgument / pow2z (5 : Int)) = N3.frac (1195753308389721975243787690065086575767109241) (803228733978564208208060384559624192800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (803228733978564208208060384559624192800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803228733978564208208060384559624192799999999 rfl
  have hInt41 : (4 : Int) * 803228733978564208208060384559624192800000000 < (1195753308389721975243787690065086575767109241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374344989254909092899121531956762956101327722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G018082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G018082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1195753308389721975243787690065086575767109241 : Int) - (Nat.log2 25100897936830131506501887017488256025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G018082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G018082F04LogDown_exact : rdn (q11EdgeS001G018082F04LogArgument / pow2z q11EdgeS001G018082F04LogK) = q11EdgeS001G018082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G018082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G018082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F04LogArgument = N3.frac (1195753308389721975243787690065086575767109241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1606457467957128416416120769119248385600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195753308389721975243787690065086575767109241 : Int) * 1 * (1606457467957128416416120769119248385600000000 : Int) = (1195753308389721975243787690065086575767109241 : Int) * 25100897936830131506501887017488256025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F04LogArgument / pow2z q11EdgeS001G018082F04LogK) = N3.frac (1195753308389721975243787690065086575767109241) (1606457467957128416416120769119248385600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1606457467957128416416120769119248385600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818412371787 : Int) * 1606457467957128416416120769119248385600000000 ≤ (1195753308389721975243787690065086575767109241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388505475522192538499626014393500386721878016 rfl
  have hInt18 : (1195753308389721975243787690065086575767109241 : Int) * 1099511627776 < ((818412371787 : Int)+1) * 1606457467957128416416120769119248385600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1217951992434935877916494754725747998878121983 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082F04LogArgument / pow2z q11EdgeS001G018082F04LogK)) = N3.frac (818412371787) 1099511627776 := root129_rdn_cert (818412371787 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082F04LogDown = N3.frac (818412371787) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818412371787 : Int) * 1099511627776 = (818412371787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082F04LogArgument / pow2z q11EdgeS001G018082F04LogK)) = q11EdgeS001G018082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082F04LogUp_exact : rup (q11EdgeS001G018082F04LogArgument / pow2z q11EdgeS001G018082F04LogK) = q11EdgeS001G018082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G018082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G018082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F04LogArgument = N3.frac (1195753308389721975243787690065086575767109241) (25100897936830131506501887017488256025000000) := rfl
  have hInt10 : (25100897936830131506501887017488256025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1606457467957128416416120769119248385600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195753308389721975243787690065086575767109241 : Int) * 1 * (1606457467957128416416120769119248385600000000 : Int) = (1195753308389721975243787690065086575767109241 : Int) * 25100897936830131506501887017488256025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F04LogArgument / pow2z q11EdgeS001G018082F04LogK) = N3.frac (1195753308389721975243787690065086575767109241) (1606457467957128416416120769119248385600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1606457467957128416416120769119248385600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818412371788 : Int)-1) * 1606457467957128416416120769119248385600000000 < (1195753308389721975243787690065086575767109241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388505475522192538499626014393500386721878015 rfl
  have hInt18 : (1195753308389721975243787690065086575767109241 : Int) * 1099511627776 ≤ (818412371788 : Int) * 1606457467957128416416120769119248385600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1217951992434935877916494754725747998878121984 rfl
  have hBridge19 : (rup (q11EdgeS001G018082F04LogArgument / pow2z q11EdgeS001G018082F04LogK)) = N3.frac (818412371788) 1099511627776 := root129_rup_cert (818412371788 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082F04LogUp = N3.frac (204603092947) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818412371788 : Int) * 274877906944 = (204603092947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082F04LogArgument / pow2z q11EdgeS001G018082F04LogK)) = q11EdgeS001G018082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082F04LogY_exact : logCoordinate q11EdgeS001G018082F04LogDown = q11EdgeS001G018082F04LogY := by
  have hBridge1 : q11EdgeS001G018082F04LogDown = N3.frac (818412371787) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818412371787 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281099255989 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082F04LogDown - (1 : Rat)) = N3.frac (-281099255989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818412371787 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917923999563 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082F04LogDown + (1 : Rat)) = N3.frac (1917923999563) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281099255989 : Int) * 1099511627776 * (1917923999563 : Int) = (-281099255989 : Int) * 1099511627776 * (1917923999563 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082F04LogDown - (1 : Rat)) / (q11EdgeS001G018082F04LogDown + (1 : Rat))) = N3.frac (-281099255989) (1917923999563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082F04LogDown = ((q11EdgeS001G018082F04LogDown - (1 : Rat)) / (q11EdgeS001G018082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082F04LogDown = N3.frac (-281099255989) (1917923999563) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt23 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281099255989 : Int) * 1917923999563 = (-281099255989 : Int) * 1917923999563 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082F04LogDown = q11EdgeS001G018082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082F04LogH0 : Rat := ((2350478145061693373975211748188152052728671604810261137992424052959652271161006318921423328071613878364156014078037555717013132 : Rat) / 2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785)
def q11EdgeS001G018082F04LogH1 : Rat := ((214230385488615924532456620619148915870368739905489323167738370213401442275387965690902231499671829507 : Rat) / 634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265)
def q11EdgeS001G018082F04LogH2 : Rat := ((35030490266896497152407291594376418296375388775922711540220232656992280649312 : Rat) / 172461278304782607868762502174253936763922007997686250402542834744261344419185)
def q11EdgeS001G018082F04LogH3 : Rat := ((1362329687754961903942235729650999364428288111029695 : Rat) / 9376889737702620472591077412816859882731835543159973)
def q11EdgeS001G018082F04LogH4 : Rat := ((41173908274555202837413748 : Rat) / 364164814341873707994905931)
def q11EdgeS001G018082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082F04LogP1 : Rat := ((79016791717569352368121 : Rat) / 3678432468099734424190969)
def q11EdgeS001G018082F04LogP2 : Rat := ((6243653373337736603060119697426598990697070641 : Rat) / 13530865422370303712252636959331688142470181158961)
def q11EdgeS001G018082F04LogP3 : Rat := ((493353458157727213094045093417533054668656403606861086214990973435561 : Rat) / 49772374691134951765876624004113690263758155266287518153692015799209623209)
def q11EdgeS001G018082F04LogP4 : Rat := ((38983207446391697690877822954289237270136430605739024479989159156312790917304412658544150881 : Rat) / 183084319078296297475652011161988802383396027569709107606445508382677324473457431803165909150599521)
def q11EdgeS001G018082F04LogP5 : Rat := ((3080327983274331401114678101510329089067469550921639672352199319553317463957666404040571417837584174345330478464601 : Rat) / 673463303697536743900294318787887991129830044734392784310762737791249079146965608185214151637083305331237990986191743925849)
def q11EdgeS001G018082F04LogP6 : Rat := ((243397634676188296026177925841360250671158109559017323898740153045571598738871866871468202372969188978408248378990517617262095571419384721 : Rat) / 2477289282394731085193865088000855853479940532609337744581182067681773633290615345250368364590701477110878642499908362504110959499974099871751457681)
theorem q11EdgeS001G018082F04LogH6_exact : hsum (q11EdgeS001G018082F04LogY ^ 2) 6 0 = q11EdgeS001G018082F04LogH6 := by
  have hBridge1 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt2 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge6 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge8 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082F04LogH5_exact : hsum (q11EdgeS001G018082F04LogY ^ 2) 5 1 = q11EdgeS001G018082F04LogH5 := by
  have hBridge1 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt2 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge6 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge8 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79016791717569352368121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3678432468099734424190969 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH6)) = q11EdgeS001G018082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F04LogY ^ 2) 5 0 q11EdgeS001G018082F04LogH6 q11EdgeS001G018082F04LogH5 q11EdgeS001G018082F04LogH6_exact hBridge32
theorem q11EdgeS001G018082F04LogH4_exact : hsum (q11EdgeS001G018082F04LogY ^ 2) 4 2 = q11EdgeS001G018082F04LogH4 := by
  have hBridge1 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt2 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge6 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge8 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F04LogH4 = N3.frac (41173908274555202837413748) (364164814341873707994905931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40462757149097078666100659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79016791717569352368121 : Int) * (1 : Int) * (40462757149097078666100659 : Int) = (79016791717569352368121 : Int) * 3678432468099734424190969 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH5) = N3.frac (79016791717569352368121) (40462757149097078666100659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40462757149097078666100659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364164814341873707994905931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40462757149097078666100659 + (79016791717569352368121 : Int) * 9) * (364164814341873707994905931 : Int) = (41173908274555202837413748 : Int) * 9 * 40462757149097078666100659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH5)) = N3.frac (41173908274555202837413748) (364164814341873707994905931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364164814341873707994905931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364164814341873707994905931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41173908274555202837413748 : Int) * 364164814341873707994905931 = (41173908274555202837413748 : Int) * 364164814341873707994905931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH5)) = q11EdgeS001G018082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F04LogY ^ 2) 4 1 q11EdgeS001G018082F04LogH5 q11EdgeS001G018082F04LogH4 q11EdgeS001G018082F04LogH5_exact hBridge32
theorem q11EdgeS001G018082F04LogH3_exact : hsum (q11EdgeS001G018082F04LogY ^ 2) 3 3 = q11EdgeS001G018082F04LogH3 := by
  have hBridge1 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt2 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge6 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge8 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F04LogH3 = N3.frac (1362329687754961903942235729650999364428288111029695) (9376889737702620472591077412816859882731835543159973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F04LogH4 = N3.frac (41173908274555202837413748) (364164814341873707994905931) := rfl
  have hInt19 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364164814341873707994905931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1339555676814660067513011058973837126104547934737139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79016791717569352368121 : Int) * (41173908274555202837413748 : Int) * (1339555676814660067513011058973837126104547934737139 : Int) = (3253430134328833775603524382451748331962882327508 : Int) * 3678432468099734424190969 * 364164814341873707994905931 := rfl
  have hBridge23 : ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH4) = N3.frac (3253430134328833775603524382451748331962882327508) (1339555676814660067513011058973837126104547934737139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1339555676814660067513011058973837126104547934737139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9376889737702620472591077412816859882731835543159973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1339555676814660067513011058973837126104547934737139 + (3253430134328833775603524382451748331962882327508 : Int) * 7) * (9376889737702620472591077412816859882731835543159973 : Int) = (1362329687754961903942235729650999364428288111029695 : Int) * 7 * 1339555676814660067513011058973837126104547934737139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH4)) = N3.frac (1362329687754961903942235729650999364428288111029695) (9376889737702620472591077412816859882731835543159973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9376889737702620472591077412816859882731835543159973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9376889737702620472591077412816859882731835543159973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1362329687754961903942235729650999364428288111029695 : Int) * 9376889737702620472591077412816859882731835543159973 = (1362329687754961903942235729650999364428288111029695 : Int) * 9376889737702620472591077412816859882731835543159973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH4)) = q11EdgeS001G018082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F04LogY ^ 2) 3 2 q11EdgeS001G018082F04LogH4 q11EdgeS001G018082F04LogH3 q11EdgeS001G018082F04LogH4_exact hBridge32
theorem q11EdgeS001G018082F04LogH2_exact : hsum (q11EdgeS001G018082F04LogY ^ 2) 2 4 = q11EdgeS001G018082F04LogH2 := by
  have hBridge1 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt2 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge6 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge8 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F04LogH2 = N3.frac (35030490266896497152407291594376418296375388775922711540220232656992280649312) (172461278304782607868762502174253936763922007997686250402542834744261344419185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F04LogH3 = N3.frac (1362329687754961903942235729650999364428288111029695) (9376889737702620472591077412816859882731835543159973) := rfl
  have hInt19 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9376889737702620472591077412816859882731835543159973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34492255660956521573752500434850787352784401599537250080508566948852268883837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79016791717569352368121 : Int) * (1362329687754961903942235729650999364428288111029695 : Int) * (34492255660956521573752500434850787352784401599537250080508566948852268883837 : Int) = (107646921187995115730958231905126188718197435277092291942333141628002353095 : Int) * 3678432468099734424190969 * 9376889737702620472591077412816859882731835543159973 := rfl
  have hBridge23 : ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH3) = N3.frac (107646921187995115730958231905126188718197435277092291942333141628002353095) (34492255660956521573752500434850787352784401599537250080508566948852268883837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34492255660956521573752500434850787352784401599537250080508566948852268883837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172461278304782607868762502174253936763922007997686250402542834744261344419185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34492255660956521573752500434850787352784401599537250080508566948852268883837 + (107646921187995115730958231905126188718197435277092291942333141628002353095 : Int) * 5) * (172461278304782607868762502174253936763922007997686250402542834744261344419185 : Int) = (35030490266896497152407291594376418296375388775922711540220232656992280649312 : Int) * 5 * 34492255660956521573752500434850787352784401599537250080508566948852268883837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH3)) = N3.frac (35030490266896497152407291594376418296375388775922711540220232656992280649312) (172461278304782607868762502174253936763922007997686250402542834744261344419185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172461278304782607868762502174253936763922007997686250402542834744261344419185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172461278304782607868762502174253936763922007997686250402542834744261344419185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35030490266896497152407291594376418296375388775922711540220232656992280649312 : Int) * 172461278304782607868762502174253936763922007997686250402542834744261344419185 = (35030490266896497152407291594376418296375388775922711540220232656992280649312 : Int) * 172461278304782607868762502174253936763922007997686250402542834744261344419185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH3)) = q11EdgeS001G018082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F04LogY ^ 2) 2 3 q11EdgeS001G018082F04LogH3 q11EdgeS001G018082F04LogH2 q11EdgeS001G018082F04LogH3_exact hBridge32
theorem q11EdgeS001G018082F04LogH1_exact : hsum (q11EdgeS001G018082F04LogY ^ 2) 1 5 = q11EdgeS001G018082F04LogH1 := by
  have hBridge1 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt2 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge6 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge8 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F04LogH1 = N3.frac (214230385488615924532456620619148915870368739905489323167738370213401442275387965690902231499671829507) (634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F04LogH2 = N3.frac (35030490266896497152407291594376418296375388775922711540220232656992280649312) (172461278304782607868762502174253936763922007997686250402542834744261344419185) := rfl
  have hInt19 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172461278304782607868762502174253936763922007997686250402542834744261344419185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79016791717569352368121 : Int) * (35030490266896497152407291594376418296375388775922711540220232656992280649312 : Int) * (634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 : Int) = (2767996953183700948078547727051849117546328062475303882293808031409132508544631958245606430729382752 : Int) * 3678432468099734424190969 * 172461278304782607868762502174253936763922007997686250402542834744261344419185 := rfl
  have hBridge23 : ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH2) = N3.frac (2767996953183700948078547727051849117546328062475303882293808031409132508544631958245606430729382752) (634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 + (2767996953183700948078547727051849117546328062475303882293808031409132508544631958245606430729382752 : Int) * 3) * (634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 : Int) = (214230385488615924532456620619148915870368739905489323167738370213401442275387965690902231499671829507 : Int) * 3 * 634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH2)) = N3.frac (214230385488615924532456620619148915870368739905489323167738370213401442275387965690902231499671829507) (634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214230385488615924532456620619148915870368739905489323167738370213401442275387965690902231499671829507 : Int) * 634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 = (214230385488615924532456620619148915870368739905489323167738370213401442275387965690902231499671829507 : Int) * 634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH2)) = q11EdgeS001G018082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F04LogY ^ 2) 1 4 q11EdgeS001G018082F04LogH2 q11EdgeS001G018082F04LogH1 q11EdgeS001G018082F04LogH2_exact hBridge32
theorem q11EdgeS001G018082F04LogH0_exact : hsum (q11EdgeS001G018082F04LogY ^ 2) 0 6 = q11EdgeS001G018082F04LogH0 := by
  have hBridge1 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt2 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge6 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge8 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082F04LogH0 = N3.frac (2350478145061693373975211748188152052728671604810261137992424052959652271161006318921423328071613878364156014078037555717013132) (2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082F04LogH1 = N3.frac (214230385488615924532456620619148915870368739905489323167738370213401442275387965690902231499671829507) (634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265) := rfl
  have hInt19 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79016791717569352368121 : Int) * (214230385488615924532456620619148915870368739905489323167738370213401442275387965690902231499671829507 : Int) * (2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 : Int) = (16927797749728556360691933588120163463810499805590140355631166512974211916770486559656292649120225391416375310883163013946347 : Int) * 3678432468099734424190969 * 634387165606296670753134218676291200258467235529042057856333686545976929300530001197969875206827340265 := rfl
  have hBridge23 : ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH1) = N3.frac (16927797749728556360691933588120163463810499805590140355631166512974211916770486559656292649120225391416375310883163013946347) (2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 + (16927797749728556360691933588120163463810499805590140355631166512974211916770486559656292649120225391416375310883163013946347 : Int) * 1) * (2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 : Int) = (2350478145061693373975211748188152052728671604810261137992424052959652271161006318921423328071613878364156014078037555717013132 : Int) * 1 * 2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH1)) = N3.frac (2350478145061693373975211748188152052728671604810261137992424052959652271161006318921423328071613878364156014078037555717013132) (2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2350478145061693373975211748188152052728671604810261137992424052959652271161006318921423328071613878364156014078037555717013132 : Int) * 2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 = (2350478145061693373975211748188152052728671604810261137992424052959652271161006318921423328071613878364156014078037555717013132 : Int) * 2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082F04LogY ^ 2) * q11EdgeS001G018082F04LogH1)) = q11EdgeS001G018082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082F04LogY ^ 2) 0 5 q11EdgeS001G018082F04LogH1 q11EdgeS001G018082F04LogH0 q11EdgeS001G018082F04LogH1_exact hBridge32
theorem q11EdgeS001G018082F04LogP0_exact : (q11EdgeS001G018082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082F04LogP0 := by
  have hBridge1 : q11EdgeS001G018082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082F04LogP1_exact : (q11EdgeS001G018082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082F04LogP1 := by
  have hBridge1 : q11EdgeS001G018082F04LogP1 = N3.frac (79016791717569352368121) (3678432468099734424190969) := rfl
  have hBridge2 : q11EdgeS001G018082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt4 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge8 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge10 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79016791717569352368121 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1 * 3678432468099734424190969 := rfl
  have hBridge15 : (q11EdgeS001G018082F04LogP0 * (q11EdgeS001G018082F04LogY ^ 2)) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79016791717569352368121 : Int) * 3678432468099734424190969 = (79016791717569352368121 : Int) * 3678432468099734424190969 := rfl
  have hBridge19 : (q11EdgeS001G018082F04LogP0 * (q11EdgeS001G018082F04LogY ^ 2)) = q11EdgeS001G018082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F04LogY ^ 2) 0 q11EdgeS001G018082F04LogP0 q11EdgeS001G018082F04LogP1 q11EdgeS001G018082F04LogP0_exact hBridge19
theorem q11EdgeS001G018082F04LogP2_exact : (q11EdgeS001G018082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082F04LogP2 := by
  have hBridge1 : q11EdgeS001G018082F04LogP2 = N3.frac (6243653373337736603060119697426598990697070641) (13530865422370303712252636959331688142470181158961) := rfl
  have hBridge2 : q11EdgeS001G018082F04LogP1 = N3.frac (79016791717569352368121) (3678432468099734424190969) := rfl
  have hBridge3 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt4 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge8 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge10 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge9.trans hBridge8
  have hInt11 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13530865422370303712252636959331688142470181158961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79016791717569352368121 : Int) * (79016791717569352368121 : Int) * (13530865422370303712252636959331688142470181158961 : Int) = (6243653373337736603060119697426598990697070641 : Int) * 3678432468099734424190969 * 3678432468099734424190969 := rfl
  have hBridge15 : (q11EdgeS001G018082F04LogP1 * (q11EdgeS001G018082F04LogY ^ 2)) = N3.frac (6243653373337736603060119697426598990697070641) (13530865422370303712252636959331688142470181158961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13530865422370303712252636959331688142470181158961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13530865422370303712252636959331688142470181158961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6243653373337736603060119697426598990697070641 : Int) * 13530865422370303712252636959331688142470181158961 = (6243653373337736603060119697426598990697070641 : Int) * 13530865422370303712252636959331688142470181158961 := rfl
  have hBridge19 : (q11EdgeS001G018082F04LogP1 * (q11EdgeS001G018082F04LogY ^ 2)) = q11EdgeS001G018082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F04LogY ^ 2) 1 q11EdgeS001G018082F04LogP1 q11EdgeS001G018082F04LogP2 q11EdgeS001G018082F04LogP1_exact hBridge19
theorem q11EdgeS001G018082F04LogP3_exact : (q11EdgeS001G018082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082F04LogP3 := by
  have hBridge1 : q11EdgeS001G018082F04LogP3 = N3.frac (493353458157727213094045093417533054668656403606861086214990973435561) (49772374691134951765876624004113690263758155266287518153692015799209623209) := rfl
  have hBridge2 : q11EdgeS001G018082F04LogP2 = N3.frac (6243653373337736603060119697426598990697070641) (13530865422370303712252636959331688142470181158961) := rfl
  have hBridge3 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt4 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge8 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge10 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge9.trans hBridge8
  have hInt11 : (13530865422370303712252636959331688142470181158961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49772374691134951765876624004113690263758155266287518153692015799209623209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6243653373337736603060119697426598990697070641 : Int) * (79016791717569352368121 : Int) * (49772374691134951765876624004113690263758155266287518153692015799209623209 : Int) = (493353458157727213094045093417533054668656403606861086214990973435561 : Int) * 13530865422370303712252636959331688142470181158961 * 3678432468099734424190969 := rfl
  have hBridge15 : (q11EdgeS001G018082F04LogP2 * (q11EdgeS001G018082F04LogY ^ 2)) = N3.frac (493353458157727213094045093417533054668656403606861086214990973435561) (49772374691134951765876624004113690263758155266287518153692015799209623209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49772374691134951765876624004113690263758155266287518153692015799209623209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49772374691134951765876624004113690263758155266287518153692015799209623209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (493353458157727213094045093417533054668656403606861086214990973435561 : Int) * 49772374691134951765876624004113690263758155266287518153692015799209623209 = (493353458157727213094045093417533054668656403606861086214990973435561 : Int) * 49772374691134951765876624004113690263758155266287518153692015799209623209 := rfl
  have hBridge19 : (q11EdgeS001G018082F04LogP2 * (q11EdgeS001G018082F04LogY ^ 2)) = q11EdgeS001G018082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F04LogY ^ 2) 2 q11EdgeS001G018082F04LogP2 q11EdgeS001G018082F04LogP3 q11EdgeS001G018082F04LogP2_exact hBridge19
theorem q11EdgeS001G018082F04LogP4_exact : (q11EdgeS001G018082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082F04LogP4 := by
  have hBridge1 : q11EdgeS001G018082F04LogP4 = N3.frac (38983207446391697690877822954289237270136430605739024479989159156312790917304412658544150881) (183084319078296297475652011161988802383396027569709107606445508382677324473457431803165909150599521) := rfl
  have hBridge2 : q11EdgeS001G018082F04LogP3 = N3.frac (493353458157727213094045093417533054668656403606861086214990973435561) (49772374691134951765876624004113690263758155266287518153692015799209623209) := rfl
  have hBridge3 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt4 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge8 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge10 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge9.trans hBridge8
  have hInt11 : (49772374691134951765876624004113690263758155266287518153692015799209623209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183084319078296297475652011161988802383396027569709107606445508382677324473457431803165909150599521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (493353458157727213094045093417533054668656403606861086214990973435561 : Int) * (79016791717569352368121 : Int) * (183084319078296297475652011161988802383396027569709107606445508382677324473457431803165909150599521 : Int) = (38983207446391697690877822954289237270136430605739024479989159156312790917304412658544150881 : Int) * 49772374691134951765876624004113690263758155266287518153692015799209623209 * 3678432468099734424190969 := rfl
  have hBridge15 : (q11EdgeS001G018082F04LogP3 * (q11EdgeS001G018082F04LogY ^ 2)) = N3.frac (38983207446391697690877822954289237270136430605739024479989159156312790917304412658544150881) (183084319078296297475652011161988802383396027569709107606445508382677324473457431803165909150599521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183084319078296297475652011161988802383396027569709107606445508382677324473457431803165909150599521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183084319078296297475652011161988802383396027569709107606445508382677324473457431803165909150599521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38983207446391697690877822954289237270136430605739024479989159156312790917304412658544150881 : Int) * 183084319078296297475652011161988802383396027569709107606445508382677324473457431803165909150599521 = (38983207446391697690877822954289237270136430605739024479989159156312790917304412658544150881 : Int) * 183084319078296297475652011161988802383396027569709107606445508382677324473457431803165909150599521 := rfl
  have hBridge19 : (q11EdgeS001G018082F04LogP3 * (q11EdgeS001G018082F04LogY ^ 2)) = q11EdgeS001G018082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F04LogY ^ 2) 3 q11EdgeS001G018082F04LogP3 q11EdgeS001G018082F04LogP4 q11EdgeS001G018082F04LogP3_exact hBridge19
theorem q11EdgeS001G018082F04LogP5_exact : (q11EdgeS001G018082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082F04LogP5 := by
  have hBridge1 : q11EdgeS001G018082F04LogP5 = N3.frac (3080327983274331401114678101510329089067469550921639672352199319553317463957666404040571417837584174345330478464601) (673463303697536743900294318787887991129830044734392784310762737791249079146965608185214151637083305331237990986191743925849) := rfl
  have hBridge2 : q11EdgeS001G018082F04LogP4 = N3.frac (38983207446391697690877822954289237270136430605739024479989159156312790917304412658544150881) (183084319078296297475652011161988802383396027569709107606445508382677324473457431803165909150599521) := rfl
  have hBridge3 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt4 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge8 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge10 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge9.trans hBridge8
  have hInt11 : (183084319078296297475652011161988802383396027569709107606445508382677324473457431803165909150599521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (673463303697536743900294318787887991129830044734392784310762737791249079146965608185214151637083305331237990986191743925849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38983207446391697690877822954289237270136430605739024479989159156312790917304412658544150881 : Int) * (79016791717569352368121 : Int) * (673463303697536743900294318787887991129830044734392784310762737791249079146965608185214151637083305331237990986191743925849 : Int) = (3080327983274331401114678101510329089067469550921639672352199319553317463957666404040571417837584174345330478464601 : Int) * 183084319078296297475652011161988802383396027569709107606445508382677324473457431803165909150599521 * 3678432468099734424190969 := rfl
  have hBridge15 : (q11EdgeS001G018082F04LogP4 * (q11EdgeS001G018082F04LogY ^ 2)) = N3.frac (3080327983274331401114678101510329089067469550921639672352199319553317463957666404040571417837584174345330478464601) (673463303697536743900294318787887991129830044734392784310762737791249079146965608185214151637083305331237990986191743925849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (673463303697536743900294318787887991129830044734392784310762737791249079146965608185214151637083305331237990986191743925849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (673463303697536743900294318787887991129830044734392784310762737791249079146965608185214151637083305331237990986191743925849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3080327983274331401114678101510329089067469550921639672352199319553317463957666404040571417837584174345330478464601 : Int) * 673463303697536743900294318787887991129830044734392784310762737791249079146965608185214151637083305331237990986191743925849 = (3080327983274331401114678101510329089067469550921639672352199319553317463957666404040571417837584174345330478464601 : Int) * 673463303697536743900294318787887991129830044734392784310762737791249079146965608185214151637083305331237990986191743925849 := rfl
  have hBridge19 : (q11EdgeS001G018082F04LogP4 * (q11EdgeS001G018082F04LogY ^ 2)) = q11EdgeS001G018082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F04LogY ^ 2) 4 q11EdgeS001G018082F04LogP4 q11EdgeS001G018082F04LogP5 q11EdgeS001G018082F04LogP4_exact hBridge19
theorem q11EdgeS001G018082F04LogP6_exact : (q11EdgeS001G018082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082F04LogP6 := by
  have hBridge1 : q11EdgeS001G018082F04LogP6 = N3.frac (243397634676188296026177925841360250671158109559017323898740153045571598738871866871468202372969188978408248378990517617262095571419384721) (2477289282394731085193865088000855853479940532609337744581182067681773633290615345250368364590701477110878642499908362504110959499974099871751457681) := rfl
  have hBridge2 : q11EdgeS001G018082F04LogP5 = N3.frac (3080327983274331401114678101510329089067469550921639672352199319553317463957666404040571417837584174345330478464601) (673463303697536743900294318787887991129830044734392784310762737791249079146965608185214151637083305331237990986191743925849) := rfl
  have hBridge3 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hInt4 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge8 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge10 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge9.trans hBridge8
  have hInt11 : (673463303697536743900294318787887991129830044734392784310762737791249079146965608185214151637083305331237990986191743925849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2477289282394731085193865088000855853479940532609337744581182067681773633290615345250368364590701477110878642499908362504110959499974099871751457681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3080327983274331401114678101510329089067469550921639672352199319553317463957666404040571417837584174345330478464601 : Int) * (79016791717569352368121 : Int) * (2477289282394731085193865088000855853479940532609337744581182067681773633290615345250368364590701477110878642499908362504110959499974099871751457681 : Int) = (243397634676188296026177925841360250671158109559017323898740153045571598738871866871468202372969188978408248378990517617262095571419384721 : Int) * 673463303697536743900294318787887991129830044734392784310762737791249079146965608185214151637083305331237990986191743925849 * 3678432468099734424190969 := rfl
  have hBridge15 : (q11EdgeS001G018082F04LogP5 * (q11EdgeS001G018082F04LogY ^ 2)) = N3.frac (243397634676188296026177925841360250671158109559017323898740153045571598738871866871468202372969188978408248378990517617262095571419384721) (2477289282394731085193865088000855853479940532609337744581182067681773633290615345250368364590701477110878642499908362504110959499974099871751457681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2477289282394731085193865088000855853479940532609337744581182067681773633290615345250368364590701477110878642499908362504110959499974099871751457681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2477289282394731085193865088000855853479940532609337744581182067681773633290615345250368364590701477110878642499908362504110959499974099871751457681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (243397634676188296026177925841360250671158109559017323898740153045571598738871866871468202372969188978408248378990517617262095571419384721 : Int) * 2477289282394731085193865088000855853479940532609337744581182067681773633290615345250368364590701477110878642499908362504110959499974099871751457681 = (243397634676188296026177925841360250671158109559017323898740153045571598738871866871468202372969188978408248378990517617262095571419384721 : Int) * 2477289282394731085193865088000855853479940532609337744581182067681773633290615345250368364590701477110878642499908362504110959499974099871751457681 := rfl
  have hBridge19 : (q11EdgeS001G018082F04LogP5 * (q11EdgeS001G018082F04LogY ^ 2)) = q11EdgeS001G018082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F04LogY ^ 2) 5 q11EdgeS001G018082F04LogP5 q11EdgeS001G018082F04LogP6 q11EdgeS001G018082F04LogP5_exact hBridge19
def q11EdgeS001G018082F04LogPositive : QI := ⟨((4248103943777 : Rat) / 1099511627776), ((1062025985961 : Rat) / 274877906944)⟩
theorem q11EdgeS001G018082F04LogPositive_exact : logPos q11EdgeS001G018082F04LogArgument q11EdgeS001G018082F04LogK = q11EdgeS001G018082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082F04LogArgument q11EdgeS001G018082F04LogK q11EdgeS001G018082F04LogDown q11EdgeS001G018082F04LogUp q11EdgeS001G018082F04LogY q11EdgeS001G018082F04LogH0 q11EdgeS001G018082F04LogP6 q11EdgeS001G018082F04LogPositive
    q11EdgeS001G018082F04LogDown_exact q11EdgeS001G018082F04LogUp_exact q11EdgeS001G018082F04LogY_exact q11EdgeS001G018082F04LogH0_exact q11EdgeS001G018082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F04LogDown = N3.frac (818412371787) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082F04LogUp = N3.frac (204603092947) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G018082F04LogY = N3.frac (-281099255989) (1917923999563) := rfl
  have hBridge7 : q11EdgeS001G018082F04LogH0 = N3.frac (2350478145061693373975211748188152052728671604810261137992424052959652271161006318921423328071613878364156014078037555717013132) (2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785) := rfl
  have hBridge8 : q11EdgeS001G018082F04LogP6 = N3.frac (243397634676188296026177925841360250671158109559017323898740153045571598738871866871468202372969188978408248378990517617262095571419384721) (2477289282394731085193865088000855853479940532609337744581182067681773633290615345250368364590701477110878642499908362504110959499974099871751457681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818412371787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818412371786 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917923999563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917923999562 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281099255989 : Int) * 1 < (0 : Int) * 1917923999563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281099255988 rfl
  have hBridge16 : q11EdgeS001G018082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G018082F04LogY) = N3.frac (281099255989) (1917923999563) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281099255989) (1917923999563))
  have hInt18 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281099255989 : Int) * (2350478145061693373975211748188152052728671604810261137992424052959652271161006318921423328071613878364156014078037555717013132 : Int) * (4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955 : Int) = (-660717657795246821928883157744421560806832685400475039402470862405546186859512957477339750473838919318650999963256166697252524834542647548 : Int) * 1917923999563 * 2333550347311964817614519814600031889264861105004670997636792886446678059244235832361767035422493652972739638767154392703066785 := rfl
  have hBridge22 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogH0) = N3.frac (-660717657795246821928883157744421560806832685400475039402470862405546186859512957477339750473838919318650999963256166697252524834542647548) (4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-660717657795246821928883157744421560806832685400475039402470862405546186859512957477339750473838919318650999963256166697252524834542647548 : Int) * (4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955 : Int) = (-1321435315590493643857766315488843121613665370800950078804941724811092373719025914954679500947677838637301999926512333394505049669085295096 : Int) * 1 * 4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogH0)) = N3.frac (-1321435315590493643857766315488843121613665370800950078804941724811092373719025914954679500947677838637301999926512333394505049669085295096) (4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2477289282394731085193865088000855853479940532609337744581182067681773633290615345250368364590701477110878642499908362504110959499974099871751457681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4751252568565056805432861020809234418473287458093497471687838441594521450278335067675968589414845564460268264040540279474874553473731836220940361077418856993403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281099255989 : Int) * (243397634676188296026177925841360250671158109559017323898740153045571598738871866871468202372969188978408248378990517617262095571419384721 : Int) * (4751252568565056805432861020809234418473287458093497471687838441594521450278335067675968589414845564460268264040540279474874553473731836220940361077418856993403 : Int) = (68418894016958956947428300221341583307381082498023518633897685795550168816726132470773168779112923306651297604834949801098372128337000857765254344069 : Int) * 1917923999563 * 2477289282394731085193865088000855853479940532609337744581182067681773633290615345250368364590701477110878642499908362504110959499974099871751457681 := rfl
  have hBridge32 : ((-q11EdgeS001G018082F04LogY) * q11EdgeS001G018082F04LogP6) = N3.frac (68418894016958956947428300221341583307381082498023518633897685795550168816726132470773168779112923306651297604834949801098372128337000857765254344069) (4751252568565056805432861020809234418473287458093497471687838441594521450278335067675968589414845564460268264040540279474874553473731836220940361077418856993403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917923999563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281099255989 : Int) * (-281099255989 : Int) * (3678432468099734424190969 : Int) = (79016791717569352368121 : Int) * 1917923999563 * 1917923999563 := rfl
  have hBridge37 : (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) = N3.frac (79016791717569352368121) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G018082F04LogY ^ 2) = (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogY) := pow_two q11EdgeS001G018082F04LogY
  have hBridge39 : (q11EdgeS001G018082F04LogY ^ 2) = N3.frac (79016791717569352368121) (3678432468099734424190969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3678432468099734424190969 - (79016791717569352368121 : Int) * 1) * (3678432468099734424190969 : Int) = (3599415676382165071822848 : Int) * 1 * 3678432468099734424190969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G018082F04LogY ^ 2)) = N3.frac (3599415676382165071822848) (3678432468099734424190969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4751252568565056805432861020809234418473287458093497471687838441594521450278335067675968589414845564460268264040540279474874553473731836220940361077418856993403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3678432468099734424190969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4649190416313063258143936948089319853579682878921905241270014276507432457488478505562807072058336881689409704061607951908836660433578919801209117506352736894976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3599415676382165071822848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68418894016958956947428300221341583307381082498023518633897685795550168816726132470773168779112923306651297604834949801098372128337000857765254344069 : Int) * 3678432468099734424190969 * (4649190416313063258143936948089319853579682878921905241270014276507432457488478505562807072058336881689409704061607951908836660433578919801209117506352736894976 : Int) = (68418894016958956947428300221341583307381082498023518633897685795550168816726132470773168779112923306651297604834949801098372128337000857765254344069 : Int) * 4751252568565056805432861020809234418473287458093497471687838441594521450278335067675968589414845564460268264040540279474874553473731836220940361077418856993403 * (3599415676382165071822848 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G018082F04LogY) * q11EdgeS001G018082F04LogP6) / ((1 : Rat) - (q11EdgeS001G018082F04LogY ^ 2))) = N3.frac (68418894016958956947428300221341583307381082498023518633897685795550168816726132470773168779112923306651297604834949801098372128337000857765254344069) (4649190416313063258143936948089319853579682878921905241270014276507432457488478505562807072058336881689409704061607951908836660433578919801209117506352736894976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4649190416313063258143936948089319853579682878921905241270014276507432457488478505562807072058336881689409704061607951908836660433578919801209117506352736894976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2324595208156531629071968474044659926789841439460952620635007138253716228744239252781403536029168440844704852030803975954418330216789459900604558753176368447488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (68418894016958956947428300221341583307381082498023518633897685795550168816726132470773168779112923306651297604834949801098372128337000857765254344069 : Int) * (2324595208156531629071968474044659926789841439460952620635007138253716228744239252781403536029168440844704852030803975954418330216789459900604558753176368447488 : Int) = (68418894016958956947428300221341583307381082498023518633897685795550168816726132470773168779112923306651297604834949801098372128337000857765254344069 : Int) * 1 * 4649190416313063258143936948089319853579682878921905241270014276507432457488478505562807072058336881689409704061607951908836660433578919801209117506352736894976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G018082F04LogY) * q11EdgeS001G018082F04LogP6) / ((1 : Rat) - (q11EdgeS001G018082F04LogY ^ 2)))) = N3.frac (68418894016958956947428300221341583307381082498023518633897685795550168816726132470773168779112923306651297604834949801098372128337000857765254344069) (2324595208156531629071968474044659926789841439460952620635007138253716228744239252781403536029168440844704852030803975954418330216789459900604558753176368447488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G018082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G018082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G018082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G018082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204603092947 : Int) * 1099511627776 - (818412371787 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G018082F04LogUp - q11EdgeS001G018082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818412371787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818412371787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818412371787 : Int) = (1 : Int) * 1099511627776 * (818412371787 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G018082F04LogUp - q11EdgeS001G018082F04LogDown) / q11EdgeS001G018082F04LogDown) = N3.frac (1) (818412371787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2324595208156531629071968474044659926789841439460952620635007138253716228744239252781403536029168440844704852030803975954418330216789459900604558753176368447488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1321435315590493643857766315488843121613665370800950078804941724811092373719025914954679500947677838637301999926512333394505049669085295096 : Int) * 2324595208156531629071968474044659926789841439460952620635007138253716228744239252781403536029168440844704852030803975954418330216789459900604558753176368447488 - (68418894016958956947428300221341583307381082498023518633897685795550168816726132470773168779112923306651297604834949801098372128337000857765254344069 : Int) * 4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955) * (2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640 : Int) = (-792732498455929896018236596475656691216029358707692489498532218575200218511542872434212688943139102859782973646746451574401704478548909404108323375973250219925263 : Int) * 4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955 * 2324595208156531629071968474044659926789841439460952620635007138253716228744239252781403536029168440844704852030803975954418330216789459900604558753176368447488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082F04LogY) * q11EdgeS001G018082F04LogP6) / ((1 : Rat) - (q11EdgeS001G018082F04LogY ^ 2))))) = N3.frac (-792732498455929896018236596475656691216029358707692489498532218575200218511542872434212688943139102859782973646746451574401704478548909404108323375973250219925263) (2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G018082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (256052729169921305806934698822172376198031126268138911898940395801834320468864091583492382441872553746760759744222506735549275531806166285056902442924376064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-792732498455929896018236596475656691216029358707692489498532218575200218511542872434212688943139102859782973646746451574401704478548909404108323375973250219925263 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640) * (256052729169921305806934698822172376198031126268138911898940395801834320468864091583492382441872553746760759744222506735549275531806166285056902442924376064000000000000000000000 : Int) = (989292501437063553901993345501307144694705926481007533588989122179446558456625808078436384998551667579474136072072230588914390930290204859942007706126586642328513978479916958753 : Int) * 2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082F04LogY) * q11EdgeS001G018082F04LogP6) / ((1 : Rat) - (q11EdgeS001G018082F04LogY ^ 2))))) + ((q11EdgeS001G018082F04LogK : Rat) * L2.lo)) = N3.frac (989292501437063553901993345501307144694705926481007533588989122179446558456625808078436384998551667579474136072072230588914390930290204859942007706126586642328513978479916958753) (256052729169921305806934698822172376198031126268138911898940395801834320468864091583492382441872553746760759744222506735549275531806166285056902442924376064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2324595208156531629071968474044659926789841439460952620635007138253716228744239252781403536029168440844704852030803975954418330216789459900604558753176368447488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1321435315590493643857766315488843121613665370800950078804941724811092373719025914954679500947677838637301999926512333394505049669085295096 : Int) * 2324595208156531629071968474044659926789841439460952620635007138253716228744239252781403536029168440844704852030803975954418330216789459900604558753176368447488 + (68418894016958956947428300221341583307381082498023518633897685795550168816726132470773168779112923306651297604834949801098372128337000857765254344069 : Int) * 4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955) * (2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640 : Int) = (-792732498297882250839061405927097317704730301267642188928097890530896564323821982467575322935653082980032120808381954107232970438011669787649851394535512685125873 : Int) * 4475572215298191309083181675599406402206205534346234315584507133978080078720743452656878620903558522404458972593768599329390190943099814955 * 2324595208156531629071968474044659926789841439460952620635007138253716228744239252781403536029168440844704852030803975954418330216789459900604558753176368447488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F04LogY) * q11EdgeS001G018082F04LogP6) / ((1 : Rat) - (q11EdgeS001G018082F04LogY ^ 2))))) = N3.frac (-792732498297882250839061405927097317704730301267642188928097890530896564323821982467575322935653082980032120808381954107232970438011669787649851394535512685125873) (2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818412371787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-792732498297882250839061405927097317704730301267642188928097890530896564323821982467575322935653082980032120808381954107232970438011669787649851394535512685125873 : Int) * 818412371787 + (1 : Int) * 2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640) * (2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640 : Int) = (-792732498294601621711280370823444847425848008925116121724979591885360410507977366903803641033407976977050170374462084740301515047716380887088987974444568392999153 : Int) * 2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640 * 818412371787 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F04LogY) * q11EdgeS001G018082F04LogP6) / ((1 : Rat) - (q11EdgeS001G018082F04LogY ^ 2))))) + ((q11EdgeS001G018082F04LogUp - q11EdgeS001G018082F04LogDown) / q11EdgeS001G018082F04LogDown)) = N3.frac (-792732498294601621711280370823444847425848008925116121724979591885360410507977366903803641033407976977050170374462084740301515047716380887088987974444568392999153) (2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G018082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (256052729169921305806934698822172376198031126268138911898940395801834320468864091583492382441872553746760759744222506735549275531806166285056902442924376064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-792732498294601621711280370823444847425848008925116121724979591885360410507977366903803641033407976977050170374462084740301515047716380887088987974444568392999153 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640) * (256052729169921305806934698822172376198031126268138911898940395801834320468864091583492382441872553746760759744222506735549275531806166285056902442924376064000000000000000000000 : Int) = (989292501452449017075198308274128247598038645454902211806515198292699599692031358558182946180090125822320427592855321574131866254482824190384765735104079240293496926035412433887 : Int) * 2684907465420794031578123587521582215442266862577400276833433244683042244199596336962521084113689549175634104095578592227353171400391826185198265359918705556848640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F04LogY) * q11EdgeS001G018082F04LogP6) / ((1 : Rat) - (q11EdgeS001G018082F04LogY ^ 2))))) + ((q11EdgeS001G018082F04LogUp - q11EdgeS001G018082F04LogDown) / q11EdgeS001G018082F04LogDown)) + ((q11EdgeS001G018082F04LogK : Rat) * L2.hi)) = N3.frac (989292501452449017075198308274128247598038645454902211806515198292699599692031358558182946180090125822320427592855321574131866254482824190384765735104079240293496926035412433887) (256052729169921305806934698822172376198031126268138911898940395801834320468864091583492382441872553746760759744222506735549275531806166285056902442924376064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (256052729169921305806934698822172376198031126268138911898940395801834320468864091583492382441872553746760759744222506735549275531806166285056902442924376064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248103943777 : Int) * 256052729169921305806934698822172376198031126268138911898940395801834320468864091583492382441872553746760759744222506735549275531806166285056902442924376064000000000000000000000 ≤ (989292501437063553901993345501307144694705926481007533588989122179446558456625808078436384998551667579474136072072230588914390930290204859942007706126586642328513978479916958753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49780605167274261285997261651563152484804784986177604650919304913357341598457632466226390318071990355044454372657681494010094146062539282191520571862153689623329443818481123328 rfl
  have hInt115 : (989292501437063553901993345501307144694705926481007533588989122179446558456625808078436384998551667579474136072072230588914390930290204859942007706126586642328513978479916958753 : Int) * 1099511627776 < ((4248103943777 : Int)+1) * 256052729169921305806934698822172376198031126268138911898940395801834320468864091583492382441872553746760759744222506735549275531806166285056902442924376064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206272124002647044520937437170609223713226341281961307248021090888476978870406459117265992123800563391716305371564825241539181385743627002865381871062222374376670556181518876671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082F04LogY) * q11EdgeS001G018082F04LogP6) / ((1 : Rat) - (q11EdgeS001G018082F04LogY ^ 2))))) + ((q11EdgeS001G018082F04LogK : Rat) * L2.lo))) = N3.frac (4248103943777) 1099511627776 := root129_rdn_cert (4248103943777 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (256052729169921305806934698822172376198031126268138911898940395801834320468864091583492382441872553746760759744222506735549275531806166285056902442924376064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248103943844 : Int)-1) * 256052729169921305806934698822172376198031126268138911898940395801834320468864091583492382441872553746760759744222506735549275531806166285056902442924376064000000000000000000000 < (989292501452449017075198308274128247598038645454902211806515198292699599692031358558182946180090125822320427592855321574131866254482824190384765735104079240293496926035412433887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66796137610758923254320484275143737721648548624835578329775877315499002144906792607453211691814140450077214627150084011898102027095675700372222594322879180448599402605352845311 rfl
  have hInt119 : (989292501452449017075198308274128247598038645454902211806515198292699599692031358558182946180090125822320427592855321574131866254482824190384765735104079240293496926035412433887 : Int) * 1099511627776 ≤ (4248103943844 : Int) * 256052729169921305806934698822172376198031126268138911898940395801834320468864091583492382441872553746760759744222506735549275531806166285056902442924376064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189256591559162382552614214547028638476382577643303333569164518486335318323957298976039170750058413296683545117072422723651173504710490584684679848601496883551400597394647154688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F04LogY) * q11EdgeS001G018082F04LogP6) / ((1 : Rat) - (q11EdgeS001G018082F04LogY ^ 2))))) + ((q11EdgeS001G018082F04LogUp - q11EdgeS001G018082F04LogDown) / q11EdgeS001G018082F04LogDown)) + ((q11EdgeS001G018082F04LogK : Rat) * L2.hi))) = N3.frac (4248103943844) 1099511627776 := root129_rup_cert (4248103943844 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G018082F04LogPositive.lo = N3.frac (4248103943777) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G018082F04LogPositive.hi = N3.frac (1062025985961) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248103943777 : Int) * 1099511627776 = (4248103943777 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082F04LogY) * q11EdgeS001G018082F04LogP6) / ((1 : Rat) - (q11EdgeS001G018082F04LogY ^ 2))))) + ((q11EdgeS001G018082F04LogK : Rat) * L2.lo))) = q11EdgeS001G018082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248103943844 : Int) * 274877906944 = (1062025985961 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G018082F04LogY * q11EdgeS001G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082F04LogY) * q11EdgeS001G018082F04LogP6) / ((1 : Rat) - (q11EdgeS001G018082F04LogY ^ 2))))) + ((q11EdgeS001G018082F04LogUp - q11EdgeS001G018082F04LogDown) / q11EdgeS001G018082F04LogDown)) + ((q11EdgeS001G018082F04LogK : Rat) * L2.hi))) = q11EdgeS001G018082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G018082F04LogValue : QI := ⟨((4248103943777 : Rat) / 1099511627776), ((1062025985961 : Rat) / 274877906944)⟩
theorem q11EdgeS001G018082F04LogValue_exact : logI q11EdgeS001G018082F04LogArgument = q11EdgeS001G018082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082F04LogArgument q11EdgeS001G018082F04LogK q11EdgeS001G018082F04LogPositive q11EdgeS001G018082F04LogValue q11EdgeS001G018082F04LogK_exact q11EdgeS001G018082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F04LogArgument = N3.frac (1195753308389721975243787690065086575767109241) (25100897936830131506501887017488256025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25100897936830131506501887017488256025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25100897936830131506501887017488256024999999 rfl
  have hInt7 : (0 : Int) * 25100897936830131506501887017488256025000000 < (1195753308389721975243787690065086575767109241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195753308389721975243787690065086575767109240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082F04LogPositive.lo = N3.frac (4248103943777) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G018082F04LogPositive.hi = N3.frac (1062025985961) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G018082F04LogValue.lo = N3.frac (4248103943777) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G018082F04LogValue.hi = N3.frac (1062025985961) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248103943777 : Int) * 1099511627776 = (4248103943777 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G018082F04LogPositive.lo = q11EdgeS001G018082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1062025985961 : Int) * 274877906944 = (1062025985961 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G018082F04LogPositive.hi = q11EdgeS001G018082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082F04AtanMagnitude : Rat := ((34575844391021884146421 : Rat) / 514094385850000000000)
def q11EdgeS001G018082F04AtanReduced : Rat := ((514094385850000000000 : Rat) / 34575844391021884146421)
def q11EdgeS001G018082F04AtanRatio : Rat := ((514094385850000000000 : Rat) / 34575844391021884146421)
def q11EdgeS001G018082F04AtanDown : Rat := ((16348198141 : Rat) / 1099511627776)
def q11EdgeS001G018082F04AtanUp : Rat := ((8174099071 : Rat) / 549755813888)
def q11EdgeS001G018082F04AtanIndex : Nat := 0
theorem q11EdgeS001G018082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082F04AtanArgument = q11EdgeS001G018082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082F04AtanArgument = N3.frac (34575844391021884146421) (514094385850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (0 : Int) * 514094385850000000000 ≤ (34575844391021884146421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34575844391021884146421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082F04AtanMagnitude = N3.frac (34575844391021884146421) (514094385850000000000) := rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34575844391021884146421 : Int) * 514094385850000000000 = (34575844391021884146421 : Int) * 514094385850000000000 := rfl
  have hBridge11 : q11EdgeS001G018082F04AtanArgument = q11EdgeS001G018082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082F04AtanMagnitude = q11EdgeS001G018082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G018082F04AtanMagnitude = N3.frac (34575844391021884146421) (514094385850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt5 : (1 : Int) * 514094385850000000000 < (34575844391021884146421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34061750005171884146420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (514094385850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34575844391021884146421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34575844391021884146421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 514094385850000000000 * (34575844391021884146421 : Int) = (514094385850000000000 : Int) * 1 * (34575844391021884146421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082F04AtanMagnitude) = N3.frac (514094385850000000000) (34575844391021884146421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082F04AtanReduced = N3.frac (514094385850000000000) (34575844391021884146421) := rfl
  have hInt14 : (34575844391021884146421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34575844391021884146421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514094385850000000000 : Int) * 34575844391021884146421 = (514094385850000000000 : Int) * 34575844391021884146421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082F04AtanMagnitude) = q11EdgeS001G018082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082F04AtanIndex_exact : atIdx q11EdgeS001G018082F04AtanReduced = q11EdgeS001G018082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G018082F04AtanReduced = N3.frac (514094385850000000000) (34575844391021884146421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34575844391021884146421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34575844391021884146420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (514094385850000000000 : Int) * 8 < (1 : Int) * 34575844391021884146421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30463089304221884146420 rfl
  have hBridge13 : q11EdgeS001G018082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082F04AtanIndex]
theorem q11EdgeS001G018082F04AtanRatio_exact : (q11EdgeS001G018082F04AtanReduced - (q11EdgeS001G018082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082F04AtanReduced * ((q11EdgeS001G018082F04AtanIndex : Rat) / 4)) = q11EdgeS001G018082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G018082F04AtanReduced = N3.frac (514094385850000000000) (34575844391021884146421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34575844391021884146421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34575844391021884146421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((514094385850000000000 : Int) * 1 - (0 : Int) * 34575844391021884146421) * (34575844391021884146421 : Int) = (514094385850000000000 : Int) * 34575844391021884146421 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082F04AtanReduced - ((q11EdgeS001G018082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (514094385850000000000) (34575844391021884146421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34575844391021884146421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514094385850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34575844391021884146421 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082F04AtanReduced * ((q11EdgeS001G018082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082F04AtanReduced * ((q11EdgeS001G018082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34575844391021884146421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34575844391021884146421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (514094385850000000000 : Int) * 1 * (34575844391021884146421 : Int) = (514094385850000000000 : Int) * 34575844391021884146421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082F04AtanReduced - ((q11EdgeS001G018082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082F04AtanReduced * ((q11EdgeS001G018082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (514094385850000000000) (34575844391021884146421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082F04AtanRatio = N3.frac (514094385850000000000) (34575844391021884146421) := rfl
  have hInt35 : (34575844391021884146421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34575844391021884146421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (514094385850000000000 : Int) * 34575844391021884146421 = (514094385850000000000 : Int) * 34575844391021884146421 := rfl
  have hBridge38 : ((q11EdgeS001G018082F04AtanReduced - ((q11EdgeS001G018082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082F04AtanReduced * ((q11EdgeS001G018082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082F04AtanDown_exact : rdn q11EdgeS001G018082F04AtanRatio = q11EdgeS001G018082F04AtanDown := by
  have hBridge1 : q11EdgeS001G018082F04AtanRatio = N3.frac (514094385850000000000) (34575844391021884146421) := rfl
  have hInt2 : 0 < (34575844391021884146421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16348198141 : Int) * 34575844391021884146421 ≤ (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19627277876762835996639 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 < ((16348198141 : Int)+1) * 34575844391021884146421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14948566514259048149781 rfl
  have hBridge5 : (rdn q11EdgeS001G018082F04AtanRatio) = N3.frac (16348198141) 1099511627776 := root129_rdn_cert (16348198141 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16348198141 : Int) * 1099511627776 = (16348198141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082F04AtanRatio) = q11EdgeS001G018082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082F04AtanUp_exact : rup q11EdgeS001G018082F04AtanRatio = q11EdgeS001G018082F04AtanUp := by
  have hBridge1 : q11EdgeS001G018082F04AtanRatio = N3.frac (514094385850000000000) (34575844391021884146421) := rfl
  have hInt2 : 0 < (34575844391021884146421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16348198142 : Int)-1) * 34575844391021884146421 < (514094385850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19627277876762835996638 rfl
  have hInt4 : (514094385850000000000 : Int) * 1099511627776 ≤ (16348198142 : Int) * 34575844391021884146421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14948566514259048149782 rfl
  have hBridge5 : (rup q11EdgeS001G018082F04AtanRatio) = N3.frac (16348198142) 1099511627776 := root129_rup_cert (16348198142 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082F04AtanUp = N3.frac (8174099071) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16348198142 : Int) * 549755813888 = (8174099071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082F04AtanRatio) = q11EdgeS001G018082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082F04AtanH0 : Rat := ((813348778034605139090645186506731867139759489953469025654497939844144833514960149147115694282456645100840609372169128818503 : Rat) / (315 * 2 ^ 400))
def q11EdgeS001G018082F04AtanH1 : Rat := ((224248893994454269382618776714202031676358795976264669237843369216471402854424571587279434943184177 : Rat) / (315 * 2 ^ 320))
def q11EdgeS001G018082F04AtanH2 : Rat := ((111293790825507794584704437473388101921120967183544002116038323526543651863 : Rat) / (315 * 2 ^ 240))
def q11EdgeS001G018082F04AtanH3 : Rat := ((13151253432157872482421588700938815190937595087405 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G018082F04AtanH4 : Rat := ((1208707149410800396278637 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G018082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082F04AtanP1 : Rat := ((267263582457395855881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G018082F04AtanP2 : Rat := ((71429822507961233878634620461112522286161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G018082F04AtanP3 : Rat := ((19090590257773647685000488439934319916742374897227297396762841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G018082F04AtanP4 : Rat := ((5102219543518845295727096208654590881569313603963892597935961196745324897972117921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G018082F04AtanP5 : Rat := ((1363637473684985553240440397675571082313149290852013838698412125108441859599545684986228899750053343401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G018082F04AtanP6 : Rat := ((364450636390202107964840390043809130030814963333945471593892915732630802834959479651924590922154740548179918362305998391281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G018082F04AtanH6_exact : hsum (-q11EdgeS001G018082F04AtanDown ^ 2) 6 0 = q11EdgeS001G018082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge8 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (-267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082F04AtanH5_exact : hsum (-q11EdgeS001G018082F04AtanDown ^ 2) 5 1 = q11EdgeS001G018082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge8 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (-267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-267263582457395855881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH6)) = q11EdgeS001G018082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F04AtanDown ^ 2) 5 0 q11EdgeS001G018082F04AtanH6 q11EdgeS001G018082F04AtanH5 q11EdgeS001G018082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f11c90059f96da4 : q11EdgeS001G018082F04AtanH4 = N3.frac (1208707149410800396278637) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanH4_exact : hsum (-q11EdgeS001G018082F04AtanDown ^ 2) 4 2 = q11EdgeS001G018082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge8 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (-267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F04AtanH4 = N3.frac (1208707149410800396278637) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f11c90059f96da4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-267263582457395855881 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-24296689314308714171 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH5) = N3.frac (-24296689314308714171) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-24296689314308714171 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208707149410800396278637 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH5)) = N3.frac (1208707149410800396278637) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208707149410800396278637 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208707149410800396278637 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH5)) = q11EdgeS001G018082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F04AtanDown ^ 2) 4 1 q11EdgeS001G018082F04AtanH5 q11EdgeS001G018082F04AtanH4 q11EdgeS001G018082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b32176e27202b435 : q11EdgeS001G018082F04AtanH3 = N3.frac (13151253432157872482421588700938815190937595087405) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanH3_exact : hsum (-q11EdgeS001G018082F04AtanDown ^ 2) 3 3 = q11EdgeS001G018082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge8 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (-267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F04AtanH3 = N3.frac (13151253432157872482421588700938815190937595087405) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b32176e27202b435
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F04AtanH4 = N3.frac (1208707149410800396278637) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f11c90059f96da4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-267263582457395855881 : Int) * (1208707149410800396278637 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-323043402893397344510684786818855137971114197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH4) = N3.frac (-323043402893397344510684786818855137971114197) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-323043402893397344510684786818855137971114197 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13151253432157872482421588700938815190937595087405 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH4)) = N3.frac (13151253432157872482421588700938815190937595087405) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13151253432157872482421588700938815190937595087405 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13151253432157872482421588700938815190937595087405 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH4)) = q11EdgeS001G018082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F04AtanDown ^ 2) 3 2 q11EdgeS001G018082F04AtanH4 q11EdgeS001G018082F04AtanH3 q11EdgeS001G018082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5878c56e49c9e683 : q11EdgeS001G018082F04AtanH2 = N3.frac (111293790825507794584704437473388101921120967183544002116038323526543651863) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanH2_exact : hsum (-q11EdgeS001G018082F04AtanDown ^ 2) 2 4 = q11EdgeS001G018082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge8 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (-267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F04AtanH2 = N3.frac (111293790825507794584704437473388101921120967183544002116038323526543651863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5878c56e49c9e683
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F04AtanH3 = N3.frac (13151253432157872482421588700938815190937595087405) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b32176e27202b435
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-267263582457395855881 : Int) * (13151253432157872482421588700938815190937595087405 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-3514851106083635808661014683152915202103663923998449124573430978278805 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH3) = N3.frac (-3514851106083635808661014683152915202103663923998449124573430978278805) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-3514851106083635808661014683152915202103663923998449124573430978278805 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111293790825507794584704437473388101921120967183544002116038323526543651863 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH3)) = N3.frac (111293790825507794584704437473388101921120967183544002116038323526543651863) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111293790825507794584704437473388101921120967183544002116038323526543651863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111293790825507794584704437473388101921120967183544002116038323526543651863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH3)) = q11EdgeS001G018082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F04AtanDown ^ 2) 2 3 q11EdgeS001G018082F04AtanH3 q11EdgeS001G018082F04AtanH2 q11EdgeS001G018082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f825f1957dca8ab9 : q11EdgeS001G018082F04AtanH1 = N3.frac (224248893994454269382618776714202031676358795976264669237843369216471402854424571587279434943184177) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanH1_exact : hsum (-q11EdgeS001G018082F04AtanDown ^ 2) 1 5 = q11EdgeS001G018082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge8 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (-267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F04AtanH1 = N3.frac (224248893994454269382618776714202031676358795976264669237843369216471402854424571587279434943184177) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f825f1957dca8ab9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F04AtanH2 = N3.frac (111293790825507794584704437473388101921120967183544002116038323526543651863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5878c56e49c9e683
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-267263582457395855881 : Int) * (111293790825507794584704437473388101921120967183544002116038323526543651863 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-29744777241289268858502433600940356925178871183871606595999604861668352542686165131584185156303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH2) = N3.frac (-29744777241289268858502433600940356925178871183871606595999604861668352542686165131584185156303) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-29744777241289268858502433600940356925178871183871606595999604861668352542686165131584185156303 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224248893994454269382618776714202031676358795976264669237843369216471402854424571587279434943184177 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH2)) = N3.frac (224248893994454269382618776714202031676358795976264669237843369216471402854424571587279434943184177) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224248893994454269382618776714202031676358795976264669237843369216471402854424571587279434943184177 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224248893994454269382618776714202031676358795976264669237843369216471402854424571587279434943184177 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH2)) = q11EdgeS001G018082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F04AtanDown ^ 2) 1 4 q11EdgeS001G018082F04AtanH2 q11EdgeS001G018082F04AtanH1 q11EdgeS001G018082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_edf91ad45811149d : q11EdgeS001G018082F04AtanH0 = N3.frac (813348778034605139090645186506731867139759489953469025654497939844144833514960149147115694282456645100840609372169128818503) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanH0_exact : hsum (-q11EdgeS001G018082F04AtanDown ^ 2) 0 6 = q11EdgeS001G018082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge8 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (-267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082F04AtanH0 = N3.frac (813348778034605139090645186506731867139759489953469025654497939844144833514960149147115694282456645100840609372169128818503) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_edf91ad45811149d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082F04AtanH1 = N3.frac (224248893994454269382618776714202031676358795976264669237843369216471402854424571587279434943184177) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f825f1957dca8ab9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-267263582457395855881 : Int) * (224248893994454269382618776714202031676358795976264669237843369216471402854424571587279434943184177 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-59933562771066650969352674216873274097834787736380887159757466159167420344827161222592000786771801468889799246331594937 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH1) = N3.frac (-59933562771066650969352674216873274097834787736380887159757466159167420344827161222592000786771801468889799246331594937) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-59933562771066650969352674216873274097834787736380887159757466159167420344827161222592000786771801468889799246331594937 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813348778034605139090645186506731867139759489953469025654497939844144833514960149147115694282456645100840609372169128818503 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH1)) = N3.frac (813348778034605139090645186506731867139759489953469025654497939844144833514960149147115694282456645100840609372169128818503) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813348778034605139090645186506731867139759489953469025654497939844144833514960149147115694282456645100840609372169128818503 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813348778034605139090645186506731867139759489953469025654497939844144833514960149147115694282456645100840609372169128818503 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082F04AtanDown ^ 2)) * q11EdgeS001G018082F04AtanH1)) = q11EdgeS001G018082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082F04AtanDown ^ 2) 0 5 q11EdgeS001G018082F04AtanH1 q11EdgeS001G018082F04AtanH0 q11EdgeS001G018082F04AtanH1_exact hBridge33
theorem q11EdgeS001G018082F04AtanP0_exact : (q11EdgeS001G018082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G018082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31097f30d86432da : q11EdgeS001G018082F04AtanP1 = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanP1_exact : (q11EdgeS001G018082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G018082F04AtanP1 = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31097f30d86432da
  have hBridge2 : q11EdgeS001G018082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge10 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (267263582457395855881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F04AtanP0 * (q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267263582457395855881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (267263582457395855881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F04AtanP0 * (q11EdgeS001G018082F04AtanDown ^ 2)) = q11EdgeS001G018082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F04AtanDown ^ 2) 0 q11EdgeS001G018082F04AtanP0 q11EdgeS001G018082F04AtanP1 q11EdgeS001G018082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b60f22e97e304fdd : q11EdgeS001G018082F04AtanP2 = N3.frac (71429822507961233878634620461112522286161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanP2_exact : (q11EdgeS001G018082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G018082F04AtanP2 = N3.frac (71429822507961233878634620461112522286161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b60f22e97e304fdd
  have hBridge2 : q11EdgeS001G018082F04AtanP1 = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31097f30d86432da
  have hBridge3 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge10 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (267263582457395855881 : Int) * (267263582457395855881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (71429822507961233878634620461112522286161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F04AtanP1 * (q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (71429822507961233878634620461112522286161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71429822507961233878634620461112522286161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (71429822507961233878634620461112522286161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F04AtanP1 * (q11EdgeS001G018082F04AtanDown ^ 2)) = q11EdgeS001G018082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F04AtanDown ^ 2) 1 q11EdgeS001G018082F04AtanP1 q11EdgeS001G018082F04AtanP2 q11EdgeS001G018082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_57e8d7565b268c47 : q11EdgeS001G018082F04AtanP3 = N3.frac (19090590257773647685000488439934319916742374897227297396762841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanP3_exact : (q11EdgeS001G018082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G018082F04AtanP3 = N3.frac (19090590257773647685000488439934319916742374897227297396762841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_57e8d7565b268c47
  have hBridge2 : q11EdgeS001G018082F04AtanP2 = N3.frac (71429822507961233878634620461112522286161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b60f22e97e304fdd
  have hBridge3 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge10 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71429822507961233878634620461112522286161 : Int) * (267263582457395855881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (19090590257773647685000488439934319916742374897227297396762841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F04AtanP2 * (q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (19090590257773647685000488439934319916742374897227297396762841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19090590257773647685000488439934319916742374897227297396762841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (19090590257773647685000488439934319916742374897227297396762841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F04AtanP2 * (q11EdgeS001G018082F04AtanDown ^ 2)) = q11EdgeS001G018082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F04AtanDown ^ 2) 2 q11EdgeS001G018082F04AtanP2 q11EdgeS001G018082F04AtanP3 q11EdgeS001G018082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6ecbabd91eb67101 : q11EdgeS001G018082F04AtanP4 = N3.frac (5102219543518845295727096208654590881569313603963892597935961196745324897972117921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanP4_exact : (q11EdgeS001G018082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G018082F04AtanP4 = N3.frac (5102219543518845295727096208654590881569313603963892597935961196745324897972117921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6ecbabd91eb67101
  have hBridge2 : q11EdgeS001G018082F04AtanP3 = N3.frac (19090590257773647685000488439934319916742374897227297396762841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_57e8d7565b268c47
  have hBridge3 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge10 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19090590257773647685000488439934319916742374897227297396762841 : Int) * (267263582457395855881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5102219543518845295727096208654590881569313603963892597935961196745324897972117921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F04AtanP3 * (q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (5102219543518845295727096208654590881569313603963892597935961196745324897972117921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5102219543518845295727096208654590881569313603963892597935961196745324897972117921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5102219543518845295727096208654590881569313603963892597935961196745324897972117921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F04AtanP3 * (q11EdgeS001G018082F04AtanDown ^ 2)) = q11EdgeS001G018082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F04AtanDown ^ 2) 3 q11EdgeS001G018082F04AtanP3 q11EdgeS001G018082F04AtanP4 q11EdgeS001G018082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a548a4e20d2fab98 : q11EdgeS001G018082F04AtanP5 = N3.frac (1363637473684985553240440397675571082313149290852013838698412125108441859599545684986228899750053343401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanP5_exact : (q11EdgeS001G018082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G018082F04AtanP5 = N3.frac (1363637473684985553240440397675571082313149290852013838698412125108441859599545684986228899750053343401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a548a4e20d2fab98
  have hBridge2 : q11EdgeS001G018082F04AtanP4 = N3.frac (5102219543518845295727096208654590881569313603963892597935961196745324897972117921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6ecbabd91eb67101
  have hBridge3 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge10 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5102219543518845295727096208654590881569313603963892597935961196745324897972117921 : Int) * (267263582457395855881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1363637473684985553240440397675571082313149290852013838698412125108441859599545684986228899750053343401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F04AtanP4 * (q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (1363637473684985553240440397675571082313149290852013838698412125108441859599545684986228899750053343401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1363637473684985553240440397675571082313149290852013838698412125108441859599545684986228899750053343401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1363637473684985553240440397675571082313149290852013838698412125108441859599545684986228899750053343401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F04AtanP4 * (q11EdgeS001G018082F04AtanDown ^ 2)) = q11EdgeS001G018082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F04AtanDown ^ 2) 4 q11EdgeS001G018082F04AtanP4 q11EdgeS001G018082F04AtanP5 q11EdgeS001G018082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fd6cbb683c7b28fc : q11EdgeS001G018082F04AtanP6 = N3.frac (364450636390202107964840390043809130030814963333945471593892915732630802834959479651924590922154740548179918362305998391281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanP6_exact : (q11EdgeS001G018082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G018082F04AtanP6 = N3.frac (364450636390202107964840390043809130030814963333945471593892915732630802834959479651924590922154740548179918362305998391281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fd6cbb683c7b28fc
  have hBridge2 : q11EdgeS001G018082F04AtanP5 = N3.frac (1363637473684985553240440397675571082313149290852013838698412125108441859599545684986228899750053343401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a548a4e20d2fab98
  have hBridge3 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16348198141 : Int) * (16348198141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (267263582457395855881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082F04AtanDown ^ 2) = (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanDown) := pow_two q11EdgeS001G018082F04AtanDown
  have hBridge10 : (q11EdgeS001G018082F04AtanDown ^ 2) = N3.frac (267263582457395855881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1363637473684985553240440397675571082313149290852013838698412125108441859599545684986228899750053343401 : Int) * (267263582457395855881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (364450636390202107964840390043809130030814963333945471593892915732630802834959479651924590922154740548179918362305998391281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082F04AtanP5 * (q11EdgeS001G018082F04AtanDown ^ 2)) = N3.frac (364450636390202107964840390043809130030814963333945471593892915732630802834959479651924590922154740548179918362305998391281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (364450636390202107964840390043809130030814963333945471593892915732630802834959479651924590922154740548179918362305998391281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (364450636390202107964840390043809130030814963333945471593892915732630802834959479651924590922154740548179918362305998391281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082F04AtanP5 * (q11EdgeS001G018082F04AtanDown ^ 2)) = q11EdgeS001G018082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082F04AtanDown ^ 2) 5 q11EdgeS001G018082F04AtanP5 q11EdgeS001G018082F04AtanP6 q11EdgeS001G018082F04AtanP5_exact hBridge19
def q11EdgeS001G018082F04AtanSeries : QI := ⟨((208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209 : Rat) / (4095 * 2 ^ 520)), ((208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS001G018082F04AtanShifted : QI := ⟨((208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209 : Rat) / (4095 * 2 ^ 520)), ((208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS001G018082F04AtanPositive : QI := ⟨((417130032905718071520156984831109411494592943117806866951922646486414941743851861408295027099107539273217830361512939362785554435382332277498339181977166602485378320746937437 : Rat) / (78105926513671875 * 2 ^ 520)), ((417130032905961898584362652476433375414645147514172218329079202077306833227203948202622119394012035336327601883526670276244444814081680658152765130665068802096684065197130659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS001G018082F04AtanValue : QI := ⟨((427690458151 : Rat) / 274877906944), ((855380916303 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_eeb6215e83f711fa : q11EdgeS001G018082F04AtanSeries.lo = N3.frac (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_777f6644f70117f3 : q11EdgeS001G018082F04AtanSeries.hi = N3.frac (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanSeries_exact : atser q11EdgeS001G018082F04AtanRatio = q11EdgeS001G018082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082F04AtanRatio q11EdgeS001G018082F04AtanDown q11EdgeS001G018082F04AtanUp q11EdgeS001G018082F04AtanH0 q11EdgeS001G018082F04AtanP6 q11EdgeS001G018082F04AtanSeries
    q11EdgeS001G018082F04AtanDown_exact q11EdgeS001G018082F04AtanUp_exact q11EdgeS001G018082F04AtanH0_exact q11EdgeS001G018082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F04AtanDown = N3.frac (16348198141) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082F04AtanUp = N3.frac (8174099071) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G018082F04AtanH0 = N3.frac (813348778034605139090645186506731867139759489953469025654497939844144833514960149147115694282456645100840609372169128818503) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_edf91ad45811149d
  have hBridge7 : q11EdgeS001G018082F04AtanP6 = N3.frac (364450636390202107964840390043809130030814963333945471593892915732630802834959479651924590922154740548179918362305998391281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fd6cbb683c7b28fc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16348198141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16348198141 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (16348198141 : Int) * (813348778034605139090645186506731867139759489953469025654497939844144833514960149147115694282456645100840609372169128818503 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (13296786981049953368550732068539952194359675080844410501705944528448378397004026005975959528780382054350659207675402528888240271002923 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanH0) = N3.frac (13296786981049953368550732068539952194359675080844410501705944528448378397004026005975959528780382054350659207675402528888240271002923) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16348198141 : Int) * (364450636390202107964840390043809130030814963333945471593892915732630802834959479651924590922154740548179918362305998391281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5958111216320569052045084957875915328128596456290990520906648471933264543945822095055920924385755605144092262304182687373489034808621 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanP6) = N3.frac (5958111216320569052045084957875915328128596456290990520906648471933264543945822095055920924385755605144092262304182687373489034808621) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5958111216320569052045084957875915328128596456290990520906648471933264543945822095055920924385755605144092262304182687373489034808621 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5958111216320569052045084957875915328128596456290990520906648471933264543945822095055920924385755605144092262304182687373489034808621 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanP6) / (13 : Rat)) = N3.frac (5958111216320569052045084957875915328128596456290990520906648471933264543945822095055920924385755605144092262304182687373489034808621) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((13296786981049953368550732068539952194359675080844410501705944528448378397004026005975959528780382054350659207675402528888240271002923 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5958111216320569052045084957875915328128596456290990520906648471933264543945822095055920924385755605144092262304182687373489034808621 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanH0) - ((q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanP6) / (13 : Rat))) = N3.frac (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((13296786981049953368550732068539952194359675080844410501705944528448378397004026005975959528780382054350659207675402528888240271002923 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5958111216320569052045084957875915328128596456290990520906648471933264543945822095055920924385755605144092262304182687373489034808621 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (208972778290990292337118169074303293588316071753526663069315114096703877337889740495152552298606245526175324554524373748265208797382683186905884446033672697439 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanH0) + ((q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanP6) / (13 : Rat))) = N3.frac (208972778290990292337118169074303293588316071753526663069315114096703877337889740495152552298606245526175324554524373748265208797382683186905884446033672697439) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8174099071 : Int) * 1099511627776 - (16348198141 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G018082F04AtanUp - q11EdgeS001G018082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((208972778290990292337118169074303293588316071753526663069315114096703877337889740495152552298606245526175324554524373748265208797382683186905884446033672697439 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanH0) + ((q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G018082F04AtanUp - q11EdgeS001G018082F04AtanDown)) = N3.frac (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082F04AtanSeries.lo = N3.frac (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eeb6215e83f711fa
  have hBridge52 : q11EdgeS001G018082F04AtanSeries.hi = N3.frac (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_777f6644f70117f3
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanH0) - ((q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanP6) / (13 : Rat))) = q11EdgeS001G018082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanH0) + ((q11EdgeS001G018082F04AtanDown * q11EdgeS001G018082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G018082F04AtanUp - q11EdgeS001G018082F04AtanDown)) = q11EdgeS001G018082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_34f453883c169b17 : q11EdgeS001G018082F04AtanShifted.lo = N3.frac (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_409d8fdaa4eb0f37 : q11EdgeS001G018082F04AtanShifted.hi = N3.frac (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanShifted_exact : atanS q11EdgeS001G018082F04AtanReduced = q11EdgeS001G018082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082F04AtanReduced q11EdgeS001G018082F04AtanRatio q11EdgeS001G018082F04AtanIndex q11EdgeS001G018082F04AtanSeries q11EdgeS001G018082F04AtanShifted
    q11EdgeS001G018082F04AtanIndex_exact q11EdgeS001G018082F04AtanRatio_exact q11EdgeS001G018082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F04AtanSeries.lo = N3.frac (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eeb6215e83f711fa
  have hBridge5 : q11EdgeS001G018082F04AtanSeries.hi = N3.frac (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_777f6644f70117f3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082F04AtanSeries.lo) = N3.frac (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082F04AtanSeries.hi) = N3.frac (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082F04AtanShifted.lo = N3.frac (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34f453883c169b17
  have hBridge17 : q11EdgeS001G018082F04AtanShifted.hi = N3.frac (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_409d8fdaa4eb0f37
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082F04AtanSeries.lo) = q11EdgeS001G018082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082F04AtanSeries.hi) = q11EdgeS001G018082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_90934097f1c38c0a : q11EdgeS001G018082F04AtanPositive.lo = N3.frac (417130032905718071520156984831109411494592943117806866951922646486414941743851861408295027099107539273217830361512939362785554435382332277498339181977166602485378320746937437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_520a36cd75ed7bf1 : q11EdgeS001G018082F04AtanPositive.hi = N3.frac (417130032905961898584362652476433375414645147514172218329079202077306833227203948202622119394012035336327601883526670276244444814081680658152765130665068802096684065197130659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082F04AtanPositive_exact : atanP q11EdgeS001G018082F04AtanMagnitude = q11EdgeS001G018082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082F04AtanMagnitude q11EdgeS001G018082F04AtanReduced q11EdgeS001G018082F04AtanShifted q11EdgeS001G018082F04AtanPositive
    q11EdgeS001G018082F04AtanReduced_exact q11EdgeS001G018082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F04AtanMagnitude = N3.frac (34575844391021884146421) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (1 : Int) * 514094385850000000000 < (34575844391021884146421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34061750005171884146420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082F04AtanShifted.lo = N3.frac (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34f453883c169b17
  have hBridge24 : q11EdgeS001G018082F04AtanShifted.hi = N3.frac (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_409d8fdaa4eb0f37
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (208972778303773852650662157261810934244319087775567172463528170959472125087555637765619492512998899018220324176423865031207368918139542647312569974362930968159 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (417130032905718071520156984831109411494592943117806866951922646486414941743851861408295027099107539273217830361512939362785554435382332277498339181977166602485378320746937437 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082F04AtanShifted.hi) = N3.frac (417130032905718071520156984831109411494592943117806866951922646486414941743851861408295027099107539273217830361512939362785554435382332277498339181977166602485378320746937437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (208972778290990292337114415464237011629813283350003201242658393080936414013861569306615234341943559658255439324342010722233968019257431551812839147941743266209 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (417130032905961898584362652476433375414645147514172218329079202077306833227203948202622119394012035336327601883526670276244444814081680658152765130665068802096684065197130659 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082F04AtanShifted.lo) = N3.frac (417130032905961898584362652476433375414645147514172218329079202077306833227203948202622119394012035336327601883526670276244444814081680658152765130665068802096684065197130659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082F04AtanPositive.lo = N3.frac (417130032905718071520156984831109411494592943117806866951922646486414941743851861408295027099107539273217830361512939362785554435382332277498339181977166602485378320746937437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90934097f1c38c0a
  have hBridge46 : q11EdgeS001G018082F04AtanPositive.hi = N3.frac (417130032905961898584362652476433375414645147514172218329079202077306833227203948202622119394012035336327601883526670276244444814081680658152765130665068802096684065197130659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_520a36cd75ed7bf1
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (417130032905718071520156984831109411494592943117806866951922646486414941743851861408295027099107539273217830361512939362785554435382332277498339181977166602485378320746937437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (417130032905718071520156984831109411494592943117806866951922646486414941743851861408295027099107539273217830361512939362785554435382332277498339181977166602485378320746937437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082F04AtanShifted.hi) = q11EdgeS001G018082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (417130032905961898584362652476433375414645147514172218329079202077306833227203948202622119394012035336327601883526670276244444814081680658152765130665068802096684065197130659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (417130032905961898584362652476433375414645147514172218329079202077306833227203948202622119394012035336327601883526670276244444814081680658152765130665068802096684065197130659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082F04AtanShifted.lo) = q11EdgeS001G018082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082F04AtanValue_exact : atanI q11EdgeS001G018082F04AtanArgument = q11EdgeS001G018082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082F04AtanArgument q11EdgeS001G018082F04AtanMagnitude q11EdgeS001G018082F04AtanPositive q11EdgeS001G018082F04AtanValue
    q11EdgeS001G018082F04AtanMagnitude_exact q11EdgeS001G018082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F04AtanArgument = N3.frac (34575844391021884146421) (514094385850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (514094385850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514094385849999999999 rfl
  have hInt7 : (0 : Int) * 514094385850000000000 ≤ (34575844391021884146421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34575844391021884146421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082F04AtanPositive.lo = N3.frac (417130032905718071520156984831109411494592943117806866951922646486414941743851861408295027099107539273217830361512939362785554435382332277498339181977166602485378320746937437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90934097f1c38c0a
  have hBridge10 : q11EdgeS001G018082F04AtanPositive.hi = N3.frac (417130032905961898584362652476433375414645147514172218329079202077306833227203948202622119394012035336327601883526670276244444814081680658152765130665068802096684065197130659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_520a36cd75ed7bf1
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1710761832604 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (417130032905718071520156984831109411494592943117806866951922646486414941743851861408295027099107539273217830361512939362785554435382332277498339181977166602485378320746937437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 105561288626810512154352308726395607245455571281680087837515543825065095878940229913556628325996917030632284869371025534637759422363604616705585992284827083646613522703450112 rfl
  have hInt13 : (417130032905718071520156984831109411494592943117806866951922646486414941743851861408295027099107539273217830361512939362785554435382332277498339181977166602485378320746937437 : Int) * 1099511627776 < ((1710761832604 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 162529402159883506999727927443784763321087412289246918421166019222008262046602616131383192235494633440025334560676144281017133888744409074362020417285067316353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS001G018082F04AtanPositive.lo) = N3.frac (1710761832604) 1099511627776 := root129_rdn_cert (1710761832604 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1710761832606 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (417130032905961898584362652476433375414645147514172218329079202077306833227203948202622119394012035336327601883526670276244444814081680658152765130665068802096684065197130659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105561290100733390155280677153508419423643578414360821709811105277995894110412355616046704575313877300740959519359802461448481835113133906326378476032586256898041201645584383 rfl
  have hInt17 : (417130032905961898584362652476433375414645147514172218329079202077306833227203948202622119394012035336327601883526670276244444814081680658152765130665068802096684065197130659 : Int) * 1099511627776 ≤ (1710761832606 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 162529400685960628998799559016671951142899405156566184548870457769077463815130490428893115986177673169916659910687367354206411475994879784741227933537308143101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS001G018082F04AtanPositive.hi) = N3.frac (1710761832606) 1099511627776 := root129_rup_cert (1710761832606 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082F04AtanValue.lo = N3.frac (427690458151) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G018082F04AtanValue.hi = N3.frac (855380916303) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710761832604 : Int) * 274877906944 = (427690458151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082F04AtanPositive.lo) = q11EdgeS001G018082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710761832606 : Int) * 549755813888 = (855380916303 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082F04AtanPositive.hi) = q11EdgeS001G018082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082F04 : EV := ⟨⟨((3623080192103 : Rat) / 549755813888), ((3623080192219 : Rat) / 549755813888)⟩, ⟨((4248103943777 : Rat) / 2199023255552), ((1062025985961 : Rat) / 549755813888)⟩, ⟨((427690458151 : Rat) / 274877906944), ((855380916303 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G018082F04AtU_exact : edge q11EdgeS001G018082F04U q11EdgeS001G018082Y = q11EdgeS001G018082F04 := by
  refine q11Edge082_exact q11EdgeS001G018082F04U q11EdgeS001G018082Y q11EdgeS001G018082F04LogArgument q11EdgeS001G018082F04AtanArgument q11EdgeS001G018082F04LogValue q11EdgeS001G018082F04AtanValue q11EdgeS001G018082F04
    q11EdgeS001G018082F04LogArgument_exact q11EdgeS001G018082F04AtanArgument_exact q11EdgeS001G018082F04LogValue_exact q11EdgeS001G018082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082F04U = N3.frac (34575844391021884146421) (5010079633781296645000) := rfl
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
  have hInt18 : (0 : Int) * 5010079633781296645000 ≤ (34575844391021884146421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34575844391021884146421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082F04LogValue.lo = N3.frac (4248103943777) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G018082F04LogValue.hi = N3.frac (1062025985961) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248103943777 : Int) * (2199023255552 : Int) = (4248103943777 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.lo) = N3.frac (4248103943777) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1062025985961 : Int) * (549755813888 : Int) = (1062025985961 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.hi) = N3.frac (1062025985961) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082F04AtanValue.lo = N3.frac (427690458151) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G018082F04AtanValue.hi = N3.frac (855380916303) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248103943777 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049080688225 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049080688225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (440691265074100754570230208921600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34575844391021884146421 : Int) * (2049080688225 : Int) * (440691265074100754570230208921600 : Int) = (2833947800828625135111382374023709 : Int) * 5010079633781296645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.lo) - (1 : Rat))) = N3.frac (2833947800828625135111382374023709) (440691265074100754570230208921600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (427690458151 : Int) * (2151812817744632590674952192 : Int) = (343551974089130424317734375 : Int) * 1002015926756259329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082F04AtanValue.lo) = N3.frac (343551974089130424317734375) (2151812817744632590674952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440691265074100754570230208921600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (440691265074100754570230208921600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2833947800828625135111382374023709 : Int) * 2151812817744632590674952192 + (343551974089130424317734375 : Int) * 440691265074100754570230208921600) * (440691265074100754570230208921600 : Int) = (2904307245122079046011654374023709 : Int) * 440691265074100754570230208921600 * 2151812817744632590674952192 := rfl
  have hBridge57 : ((q11EdgeS001G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F04AtanValue.lo)) = N3.frac (2904307245122079046011654374023709) (440691265074100754570230208921600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1062025985961 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512270172073 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.hi) - (1 : Rat)) = N3.frac (512270172073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2754320406713129716063938805760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34575844391021884146421 : Int) * (512270172073 : Int) * (2754320406713129716063938805760000 : Int) = (17712173755758052487995756397100733 : Int) * 5010079633781296645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.hi) - (1 : Rat))) = N3.frac (17712173755758052487995756397100733) (2754320406713129716063938805760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (855380916303 : Int) * (4303625635489265181349904384 : Int) = (687103948179064121113359375 : Int) * 1002015926756259329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082F04AtanValue.hi) = N3.frac (687103948179064121113359375) (4303625635489265181349904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2754320406713129716063938805760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2754320406713129716063938805760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17712173755758052487995756397100733 : Int) * 4303625635489265181349904384 + (687103948179064121113359375 : Int) * 2754320406713129716063938805760000) * (2754320406713129716063938805760000 : Int) = (18151920282592653525508306397100733 : Int) * 2754320406713129716063938805760000 * 4303625635489265181349904384 := rfl
  have hBridge77 : ((q11EdgeS001G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F04AtanValue.hi)) = N3.frac (18151920282592653525508306397100733) (2754320406713129716063938805760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440691265074100754570230208921600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7246160384206 : Int) * 440691265074100754570230208921600 ≤ (2904307245122079046011654374023709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233254921041460360309908474691584 rfl
  have hInt80 : (2904307245122079046011654374023709 : Int) * 1099511627776 < ((7246160384206 : Int)+1) * 440691265074100754570230208921600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207436344032640394260321734230015 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F04AtanValue.lo))) = N3.frac (7246160384206) 1099511627776 := root129_rdn_cert (7246160384206 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2754320406713129716063938805760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7246160384438 : Int)-1) * 2754320406713129716063938805760000 < (18151920282592653525508306397100733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552176441503633266856517915639807 rfl
  have hInt84 : (18151920282592653525508306397100733 : Int) * 1099511627776 ≤ (7246160384438 : Int) * 2754320406713129716063938805760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202143965209496449207420890120192 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F04AtanValue.hi))) = N3.frac (7246160384438) 1099511627776 := root129_rup_cert (7246160384438 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082F04.g.lo = N3.frac (3623080192103) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7246160384206 : Int) * 549755813888 = (3623080192103 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F04AtanValue.lo))) = q11EdgeS001G018082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082F04.g.hi = N3.frac (3623080192219) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7246160384438 : Int) * 549755813888 = (3623080192219 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082F04AtanValue.hi))) = q11EdgeS001G018082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082F04.l.lo = N3.frac (4248103943777) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248103943777 : Int) * 2199023255552 = (4248103943777 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.lo) = q11EdgeS001G018082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082F04.l.hi = N3.frac (1062025985961) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1062025985961 : Int) * 549755813888 = (1062025985961 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082F04LogValue.hi) = q11EdgeS001G018082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082F04.a.lo = N3.frac (427690458151) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (427690458151 : Int) * 274877906944 = (427690458151 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G018082F04AtanValue.lo = q11EdgeS001G018082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082F04.a.hi = N3.frac (855380916303) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (855380916303 : Int) * 549755813888 = (855380916303 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G018082F04AtanValue.hi = q11EdgeS001G018082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082F04_exact : edge (q11EdgeS001G018082X + frequencyEdge 4) q11EdgeS001G018082Y = q11EdgeS001G018082F04 := by
  rw [q11EdgeS001G018082F04U_exact]
  exact q11EdgeS001G018082F04AtU_exact

end Li2Lean.P0.Q11Data
end
